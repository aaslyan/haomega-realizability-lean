/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import HAomega.Syntax

/-!
# Modified realizability: the substitution lemmas

Realizability depends on the environment only pointwise, and commutes with renaming
and substitution. Because `Formula` is indexed by its realizer type, `φ.subst s` and
`φ` have the same realizer type by construction, so these lemmas need no casts.
-/

-- `TIOrder` has no parameters on purpose: every theorem holds for an arbitrary
-- order, so it is assumed locally, never declared as a global instance.
set_option linter.concreteInstances false

@[expose] public section

namespace HAomega

variable [TIOrder]

/-- **Realizability depends on the environment only pointwise.** -/
theorem MR_congrEnv : {Γ : List Ty} → {a : Ty} → (φ : Formula Γ a) →
    (e e' : Env Γ) → (∀ τ v, e τ v = e' τ v) → (x : a.interp) →
    MR φ e x → MR φ e' x := by
  intro Γ a φ
  induction φ with
  | bot => intro e e' _ x hx; exact hx
  | eq s t =>
      intro e e' h x hx
      have he : e = e' := by funext τ v; exact h τ v
      simpa [he] using hx
  | and _ _ iha ihb =>
      intro e e' h x hx; exact ⟨iha e e' h x.1 hx.1, ihb e e' h x.2 hx.2⟩
  | or _ _ iha ihb =>
      intro e e' h x hx
      exact ⟨fun k ↦ iha e e' h _ (hx.1 k), fun k ↦ ihb e e' h _ (hx.2 k)⟩
  | imp _ _ iha ihb =>
      intro e e' h x hx z hz
      exact ihb e e' h _ (hx z (iha e' e (fun τ v ↦ (h τ v).symm) z hz))
  | all τ _ ih =>
      intro e e' h x hx v
      exact ih _ _ (by intro σ w; cases w <;> simp [Env.cons, h]) _ (hx v)
  | ex τ _ ih =>
      intro e e' h x hx
      exact ih _ _ (by intro σ w; cases w <;> simp [Env.cons, h]) _ hx

/-- Renaming commutes with realizability. -/
theorem MR_rename {Γ : List Ty} {a : Ty} (φ : Formula Γ a) :
    ∀ {Δ : List Ty} (ρ : Ren Γ Δ) (e : Env Δ) (x : a.interp),
      MR (φ.rename ρ) e x ↔ MR φ (fun _ v ↦ e _ (ρ _ v)) x := by
  induction φ with
  | bot => intros; exact Iff.rfl
  | eq s t => intro Δ ρ e x; simp only [Formula.rename, MR, Tm.eval_rename]
  | and _ _ iha ihb =>
      intro Δ ρ e x; simp only [Formula.rename, MR]
      exact and_congr (iha ρ e x.1) (ihb ρ e x.2)
  | or _ _ iha ihb =>
      intro Δ ρ e x; simp only [Formula.rename, MR]
      exact and_congr (imp_congr Iff.rfl (iha ρ e x.2.1))
        (imp_congr Iff.rfl (ihb ρ e x.2.2))
  | imp _ _ iha ihb =>
      intro Δ ρ e x; simp only [Formula.rename, MR]
      exact forall_congr' fun z ↦ imp_congr (iha ρ e z) (ihb ρ e (x z))
  | all τ _ ih =>
      intro Δ ρ e x; simp only [Formula.rename, MR]
      refine forall_congr' fun v ↦ ?_
      refine (ih ρ.ext (Env.cons v e) (x v)).trans (Iff.of_eq ?_)
      congr 1; funext σ w; cases w <;> rfl
  | ex τ _ ih =>
      intro Δ ρ e x; simp only [Formula.rename, MR]
      refine (ih ρ.ext (Env.cons x.1 e) x.2).trans (Iff.of_eq ?_)
      congr 1; funext σ w; cases w <;> rfl

/-- Weakening a formula and realizing in an extended environment. -/
theorem MR_wk {Γ : List Ty} {σ a : Ty} (φ : Formula Γ a) (v : σ.interp)
    (e : Env Γ) (x : a.interp) :
    MR (φ.wk (σ := σ)) (Env.cons v e) x ↔ MR φ e x := by
  have h : (fun (τ' : Ty) (w : Var Γ τ') ↦ Env.cons v e τ' (Ren.wk σ τ' w))
      = e := by funext τ' w; rfl
  rw [Formula.wk, MR_rename, h]

/-- **Substitution commutes with realizability** — the lemma the whole redesign
exists to make statable without a cast. -/
theorem MR_subst {Γ : List Ty} {a : Ty} (φ : Formula Γ a) :
    ∀ {Δ : List Ty} (s : Sub Γ Δ) (e : Env Δ) (x : a.interp),
      MR (φ.subst s) e x ↔ MR φ (fun _ v ↦ (s _ v).eval e) x := by
  induction φ with
  | bot => intros; exact Iff.rfl
  | eq x y => intro Δ s e z; simp only [Formula.subst, MR, Tm.eval_subst]
  | and _ _ iha ihb =>
      intro Δ s e x; simp only [Formula.subst, MR]
      exact and_congr (iha s e x.1) (ihb s e x.2)
  | or _ _ iha ihb =>
      intro Δ s e x; simp only [Formula.subst, MR]
      exact and_congr (imp_congr Iff.rfl (iha s e x.2.1))
        (imp_congr Iff.rfl (ihb s e x.2.2))
  | imp _ _ iha ihb =>
      intro Δ s e x; simp only [Formula.subst, MR]
      exact forall_congr' fun z ↦ imp_congr (iha s e z) (ihb s e (x z))
  | all τ _ ih =>
      intro Δ s e x; simp only [Formula.subst, MR]
      refine forall_congr' fun v ↦ ?_
      refine (ih s.ext (Env.cons v e) (x v)).trans (Iff.of_eq ?_)
      congr 1; funext σ w
      cases w with
      | here => rfl
      | there w => exact Tm.eval_wk (s _ w) v e
  | ex τ _ ih =>
      intro Δ s e x; simp only [Formula.subst, MR]
      refine (ih s.ext (Env.cons x.1 e) x.2).trans (Iff.of_eq ?_)
      congr 1; funext σ w
      cases w with
      | here => rfl
      | there w => exact Tm.eval_wk (s _ w) x.1 e

/-- **Single substitution commutes with realizability.**  The shape `allE`,
`exI`, `ind` and `eqSubst` all need. -/
theorem MR_subst1 {Γ : List Ty} {c a : Ty} (φ : Formula (c :: Γ) a)
    (u : Tm Γ c) (e : Env Γ) (x : a.interp) :
    MR (φ.subst1 u) e x ↔ MR φ (Env.cons (u.eval e) e) x := by
  rw [Formula.subst1, MR_subst]
  have h : (fun (σ : Ty) (v : Var (c :: Γ) σ) ↦ (Sub.one u σ v).eval e)
      = Env.cons (u.eval e) e := by funext σ v; cases v <;> rfl
  rw [h]

/-! ## Canonical inhabitants -/

/-- A canonical closed term at every finite type, for `∨`-introduction's unused
branch and for `⊥`-elimination. -/
def Tm.dflt : {Γ : List Ty} → (τ : Ty) → Tm Γ τ
  | _, .unit => .star
  | _, .nat => .zero
  | _, .arrow _ b => .lam (Tm.dflt b)
  | _, .prod a b => .pair (Tm.dflt a) (Tm.dflt b)

end HAomega
