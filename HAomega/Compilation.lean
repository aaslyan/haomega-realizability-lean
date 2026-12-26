/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import HAomega.Soundness

/-!
# Certified compilation to an untyped target

`hsOf` compiles a System T term to the untyped target `HsTm`, whose meaning is the
big-step evaluation relation `HsEval`. Since the compiler erases types, its correctness
cannot be an equation between values; it is the logical relation `Rel τ x v`, equality
at `ℕ` and closure under application at function types.

* `HsEval.det`: target evaluation is deterministic.
* `hsOf_correct`: in related environments, the compiled program evaluates, and its value
  is related to the source term's value, at every type. The `tiRec` case is a
  well-founded induction along `≺`, as in soundness and continuity.
* `hsOf_closed_nat`: a closed program of type `ℕ` evaluates to exactly the number the
  source term denotes, and to no other value.
* `soundness_closed_hs`: every closed derivation has a realizer that is a closed System T
  term, and the compiled program for that term computes the realizer.

What the target leaves to an implementation: the decision procedure of `≺` (the
semantics of `prec` and of the guard of the recursive caller), and, for a runtime that
does not check termination, the descent along `≺`, which is proved here on the source
side.
-/

-- `TIOrder` has no parameters on purpose: every theorem holds for an arbitrary
-- order, so it is assumed locally, never declared as a global instance.
set_option linter.concreteInstances false

@[expose] public section

namespace HAomega

variable [TIOrder]

/-! ## Determinism -/

/-- **Target evaluation is deterministic.** -/
theorem HsEval.det {t : HsTm} {ρ : List HsVal} {v w : HsVal} (h₁ : HsEval t ρ v)
    (h₂ : HsEval t ρ w) : v = w := by
  induction h₁ generalizing w with
  | var h => cases h₂ with | var h' => rw [h] at h'; exact Option.some.inj h'
  | lam => cases h₂; rfl
  | app _ _ _ ihf iha ihb =>
      cases h₂ with
      | app hf ha hb =>
          cases ihf hf; cases iha ha; exact ihb hb
      | appRec hf _ => cases ihf hf
      | appRec2 hf _ _ _ => cases ihf hf
      | appRec2Dflt hf _ _ _ => cases ihf hf
  | unit => cases h₂; rfl
  | pair _ _ iha ihb => cases h₂ with | pair ha hb => rw [iha ha, ihb hb]
  | fst _ ih => cases h₂ with | fst h => cases ih h; rfl
  | snd _ ih => cases h₂ with | snd h => cases ih h; rfl
  | lit => cases h₂; rfl
  | succ _ ih => cases h₂ with | succ h => cases ih h; rfl
  | add _ _ iha ihb => cases h₂ with | add ha hb => cases iha ha; cases ihb hb; rfl
  | recZero _ _ ihn ihz =>
      cases h₂ with
      | recZero _ hz => exact ihz hz
      | recSucc hn _ => cases ihn hn
  | recSucc _ _ ihn ihs =>
      cases h₂ with
      | recZero hn _ => cases ihn hn
      | recSucc hn hs => cases ihn hn; exact ihs hs
  | prec _ _ iha ihb => cases h₂ with | prec ha hb => cases iha ha; cases ihb hb; rfl
  | tiRec _ _ ihn ihs => cases h₂ with | tiRec hn hs => cases ihn hn; exact ihs hs
  | recFun => cases h₂; rfl
  | appRec _ _ ihf iha =>
      cases h₂ with
      | app hf _ _ => cases ihf hf
      | appRec hf ha => cases ihf hf; cases iha ha; rfl
      | appRec2 hf _ _ _ => cases ihf hf
      | appRec2Dflt hf _ _ _ => cases ihf hf
  | appRec2 _ _ hlt _ ihf _ ihr =>
      cases h₂ with
      | app hf _ _ => cases ihf hf
      | appRec hf _ => cases ihf hf
      | appRec2 hf _ _ hr => cases ihf hf; exact ihr hr
      | appRec2Dflt hf _ hlt' _ => cases ihf hf; exact absurd hlt hlt'
  | appRec2Dflt _ _ hlt _ ihf _ ihr =>
      cases h₂ with
      | app hf _ _ => cases ihf hf
      | appRec hf _ => cases ihf hf
      | appRec2 hf _ hlt' _ => cases ihf hf; exact absurd hlt' hlt
      | appRec2Dflt hf _ _ hr => cases ihf hf; exact ihr hr

/-! ## Application -/

theorem HsEval.appOf {F A : HsTm} {ρ : List HsVal} {v w r : HsVal}
    (hF : HsEval F ρ v) (hA : HsEval A ρ w) (hr : HsApp v w r) :
    HsEval (.app F A) ρ r := by
  rcases hr with ⟨b, ρ', rfl, hb⟩ | ⟨s, d, ρ', x, y, rfl, rfl, rfl⟩
    | ⟨s, d, ρ', x, y, rfl, ⟨hlt, hr⟩ | ⟨hlt, hr⟩⟩
  · exact HsEval.app hF hA hb
  · exact HsEval.appRec hF hA
  · exact HsEval.appRec2 hF hA hlt hr
  · exact HsEval.appRec2Dflt hF hA hlt hr

theorem RelEnv.cons {Γ : List Ty} {σ : Ty} {e : Env Γ} {ρ : List HsVal}
    (hρ : RelEnv e ρ) {x : σ.interp} {w : HsVal} (hx : Rel σ x w) :
    RelEnv (Env.cons x e) (w :: ρ) := by
  intro τ v
  cases v with
  | here => exact ⟨w, by simp [Var.idx], hx⟩
  | there v =>
      obtain ⟨u, hu, hru⟩ := hρ τ v
      exact ⟨u, by simpa [Var.idx] using hu, hru⟩

/-- The carried default denotes `Ty.dfltVal`. -/
theorem hsDflt_rel : ∀ (τ : Ty) (ρ : List HsVal),
    ∃ v, HsEval (hsDflt τ) ρ v ∧ Rel τ (Ty.dfltVal τ) v
  | .unit, _ => ⟨.unit, HsEval.unit, rfl⟩
  | .nat, _ => ⟨.nat 0, HsEval.lit, rfl⟩
  | .prod a b, ρ => by
      obtain ⟨x, hx, hrx⟩ := hsDflt_rel a ρ
      obtain ⟨y, hy, hry⟩ := hsDflt_rel b ρ
      exact ⟨.pair x y, HsEval.pair hx hy, ⟨x, y, rfl, hrx, hry⟩⟩
  | .arrow a b, ρ => by
      refine ⟨.clos (hsDflt b) ρ, HsEval.lam, ?_⟩
      intro x w _
      obtain ⟨r, hr, hrr⟩ := hsDflt_rel b (w :: ρ)
      exact ⟨r, Or.inl ⟨_, _, rfl, hr⟩, hrr⟩

/-! ## Correctness -/

/-- **Compiler correctness.** In related environments, the compiled program evaluates,
and its value is related to the source term's value at the term's type. -/
theorem hsOf_correct {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) (e : Env Γ) (ρ : List HsVal)
    (hρ : RelEnv e ρ) : ∃ v, HsEval (hsOf t) ρ v ∧ Rel τ (t.eval e) v := by
  induction t generalizing ρ with
  | var v =>
      obtain ⟨w, hw, hrw⟩ := hρ _ v
      exact ⟨w, HsEval.var hw, hrw⟩
  | lam b ih =>
      refine ⟨.clos (hsOf b) ρ, HsEval.lam, ?_⟩
      intro x w hx
      obtain ⟨r, hr, hrr⟩ := ih (Env.cons x e) (w :: ρ) (hρ.cons hx)
      exact ⟨r, Or.inl ⟨_, _, rfl, hr⟩, hrr⟩
  | app f a ihf iha =>
      obtain ⟨vf, hvf, hrf⟩ := ihf e ρ hρ
      obtain ⟨va, hva, hra⟩ := iha e ρ hρ
      obtain ⟨r, hap, hrr⟩ := hrf _ _ hra
      exact ⟨r, HsEval.appOf hvf hva hap, hrr⟩
  | star => exact ⟨.unit, HsEval.unit, rfl⟩
  | pair a b iha ihb =>
      obtain ⟨x, hx, hrx⟩ := iha e ρ hρ
      obtain ⟨y, hy, hry⟩ := ihb e ρ hρ
      exact ⟨.pair x y, HsEval.pair hx hy, ⟨x, y, rfl, hrx, hry⟩⟩
  | fst t ih =>
      obtain ⟨v, hv, x, y, rfl, hrx, _⟩ := ih e ρ hρ
      exact ⟨x, HsEval.fst hv, hrx⟩
  | snd t ih =>
      obtain ⟨v, hv, x, y, rfl, _, hry⟩ := ih e ρ hρ
      exact ⟨y, HsEval.snd hv, hry⟩
  | zero => exact ⟨.nat 0, HsEval.lit, rfl⟩
  | succ t ih =>
      obtain ⟨v, hv, hrv⟩ := ih e ρ hρ
      subst hrv
      exact ⟨_, HsEval.succ hv, rfl⟩
  | add a b iha ihb =>
      obtain ⟨x, hx, hrx⟩ := iha e ρ hρ
      obtain ⟨y, hy, hry⟩ := ihb e ρ hρ
      subst hrx; subst hry
      exact ⟨_, HsEval.add hx hy, rfl⟩
  | prec a b iha ihb =>
      obtain ⟨x, hx, hrx⟩ := iha e ρ hρ
      obtain ⟨y, hy, hry⟩ := ihb e ρ hρ
      subst hrx; subst hry
      exact ⟨_, HsEval.prec hx hy, rfl⟩
  | recNat z s n ihz ihs ihn =>
      obtain ⟨vn, hvn, hrn⟩ := ihn e ρ hρ
      subst hrn
      obtain ⟨vs, hvs, hrs⟩ := ihs e ρ hρ
      -- the recursion at every depth, for any index program denoting it
      have key : ∀ k : ℕ, ∃ v,
          (∀ N, HsEval N ρ (.nat k) → HsEval (.natRec (hsOf z) (hsOf s) N) ρ v) ∧
          Rel _ (Nat.rec (motive := fun _ ↦ _) (z.eval e)
            (fun j ih ↦ s.eval e j ih) k) v := by
        intro k
        induction k with
        | zero =>
            obtain ⟨v0, hv0, hr0⟩ := ihz e ρ hρ
            exact ⟨v0, fun N hN ↦ HsEval.recZero hN hv0, hr0⟩
        | succ k ihk =>
            obtain ⟨vk, hvk, hrk⟩ := ihk
            obtain ⟨r1, hap1, hr1⟩ := hrs k (.nat k) rfl
            obtain ⟨r2, hap2, hr2⟩ := hr1 _ vk hrk
            refine ⟨r2, fun N hN ↦ HsEval.recSucc hN ?_, hr2⟩
            exact HsEval.appOf (HsEval.appOf hvs HsEval.lit hap1) (hvk _ HsEval.lit) hap2
      obtain ⟨v, hv, hrv⟩ := key (n.eval e)
      exact ⟨v, hv _ hvn, hrv⟩
  | @tiRec _ τ' s n ihs ihn =>
      obtain ⟨vs, hvs, hrs⟩ := ihs e ρ hρ
      obtain ⟨vn, hvn, hrn⟩ := ihn e ρ hρ
      have hvn' : HsEval (hsOf n) ρ (.nat (n.eval e)) := hrn ▸ hvn
      -- the recursion at every point, for any index program denoting it
      have key : ∀ x : ℕ, ∀ N : HsTm, HsEval N ρ (.nat x) →
          ∃ v, HsEval (.tiRec (hsOf s) N (hsDflt τ')) ρ v ∧
            Rel τ' (tiRecVal (s.eval e) x) v := by
        intro x
        induction x using TIOrder.wf.induction with
        | _ x ihx =>
            intro N hN
            obtain ⟨r1, hap1, hr1⟩ := hrs x (.nat x) rfl
            have hguard : Rel (.arrow .nat (.arrow .unit τ'))
                (fun y (_ : Unit) ↦
                  if _h : TIOrder.lt y x then tiRecVal (s.eval e) y else Ty.dfltVal τ')
                (.caller (hsOf s) (hsDflt τ') ρ x) := by
              intro y w hw
              have hw' : w = .nat y := hw
              subst hw'
              refine ⟨.caller2 (hsOf s) (hsDflt τ') ρ x y,
                Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, rfl⟩), ?_⟩
              intro u wu _
              by_cases hlt : TIOrder.lt y x
              · obtain ⟨v', hv', hrv'⟩ := ihx y hlt (.lit y) HsEval.lit
                exact ⟨v', Or.inr (Or.inr ⟨_, _, _, _, _, rfl, Or.inl ⟨hlt, hv'⟩⟩), by
                  simpa only [hlt, ↓reduceDIte] using hrv'⟩
              · obtain ⟨v', hv', hrv'⟩ := hsDflt_rel τ' ρ
                exact ⟨v', Or.inr (Or.inr ⟨_, _, _, _, _, rfl, Or.inr ⟨hlt, hv'⟩⟩), by
                  simpa only [hlt, ↓reduceDIte] using hrv'⟩
            obtain ⟨r2, hap2, hr2⟩ := hr1 _ _ hguard
            refine ⟨r2, HsEval.tiRec hN
              (HsEval.appOf (HsEval.appOf hvs HsEval.lit hap1) HsEval.recFun hap2), ?_⟩
            rw [tiRecVal]
            exact hr2
      exact key (n.eval e) (hsOf n) hvn'

/-- **A closed program of type `ℕ`** evaluates to the number its source denotes, and to
nothing else. -/
theorem hsOf_closed_nat (t : Tm [] .nat) :
    HsEval (hsOf t) [] (.nat (t.eval Env.nil)) ∧
      ∀ v, HsEval (hsOf t) [] v → v = .nat (t.eval Env.nil) := by
  obtain ⟨v, hv, hrv⟩ := hsOf_correct t Env.nil [] (fun _ v ↦ nomatch v)
  have hv' : HsEval (hsOf t) [] (.nat (t.eval Env.nil)) := hrv ▸ hv
  exact ⟨hv', fun w hw ↦ hw.det hv'⟩

/-- **A closed program of type `ℕ → ℕ`**, applied to any numeral, evaluates to the
value of its source at that number, and to nothing else. -/
theorem hsOf_closed_fun (t : Tm [] (.arrow .nat .nat)) (n : ℕ) :
    HsEval (.app (hsOf t) (.lit n)) [] (.nat (t.eval Env.nil n)) ∧
      ∀ v, HsEval (.app (hsOf t) (.lit n)) [] v → v = .nat (t.eval Env.nil n) := by
  obtain ⟨f, hf, hrf⟩ := hsOf_correct t Env.nil [] (fun _ v ↦ nomatch v)
  obtain ⟨r, hap, hrr⟩ := hrf n (.nat n) rfl
  have h : HsEval (.app (hsOf t) (.lit n)) [] (.nat (t.eval Env.nil n)) :=
    hrr ▸ HsEval.appOf hf HsEval.lit hap
  exact ⟨h, fun w hw ↦ hw.det h⟩

/-- **Soundness, compiled**: every closed derivation has a realizer that is the value of
a closed System T term, and the compiled program for that term evaluates to a value
related to the realizer. -/
theorem soundness_closed_hs {a : Ty} {φ : Formula [] a} (D : Deriv Ctx.nil φ) :
    ∃ t : Tm [] a, MR φ Env.nil (t.eval Env.nil) ∧
      ∃ v, HsEval (hsOf t) [] v ∧ Rel a (t.eval Env.nil) v := by
  obtain ⟨t, ht⟩ := soundness_closed D
  exact ⟨t, ht, hsOf_correct t Env.nil [] (fun _ v ↦ nomatch v)⟩

end HAomega
