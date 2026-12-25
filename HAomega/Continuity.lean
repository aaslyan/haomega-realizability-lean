/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import HAomega.Syntax

/-!
# Continuity: every System T term denotes a continuous functional

The proof is an oracle-parameterized logical relation. `Tracked τ X` says that the
family `X : (ℕ → ℕ) → τ.interp` of type-`τ` objects, varying over an oracle `α`, is
continuous in `α` at base type, and stays so under application to tracked families at
function type. Every term is tracked (`eval_tracked`), by induction on the term, one
case per constructor. Applied to the identity family at type `ℕ → ℕ`, this makes every
closed term of type `(ℕ → ℕ) → ℕ` a continuous type-2 functional (`eval_continuous2`).

Nothing about `≺` is used except that it is well-founded and decidable: the `tiRec`
case is a well-founded induction along `≺`.
-/

-- `TIOrder` has no parameters on purpose: every theorem holds for an arbitrary
-- order, so it is assumed locally, never declared as a global instance.
set_option linter.concreteInstances false

@[expose] public section

namespace HAomega

/-! ## Continuity at base type -/

/-- Constants are continuous. -/
theorem continuous2_const (c : ℕ) : Continuous2 fun _ ↦ c :=
  fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩

/-- A binary operation applied to two continuous families is continuous. -/
theorem continuous2_binop {F G : (ℕ → ℕ) → ℕ} (op : ℕ → ℕ → ℕ)
    (hF : Continuous2 F) (hG : Continuous2 G) :
    Continuous2 fun α ↦ op (F α) (G α) := by
  intro α
  obtain ⟨m, hm⟩ := hF α
  obtain ⟨n, hn⟩ := hG α
  refine ⟨Nat.max m n, fun β hβ ↦ ?_⟩
  show op (F α) (G α) = op (F β) (G β)
  rw [hm β fun i hi ↦ hβ i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)),
    hn β fun i hi ↦ hβ i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))]

/-- Evaluating the oracle at a continuously computed point is continuous. This is the
only place the oracle is inspected. -/
theorem continuous2_eval {Z : (ℕ → ℕ) → ℕ} (hZ : Continuous2 Z) :
    Continuous2 fun α ↦ α (Z α) := by
  intro α
  obtain ⟨n, hn⟩ := hZ α
  refine ⟨Nat.max n (Z α + 1), fun β hβ ↦ ?_⟩
  show α (Z α) = β (Z β)
  have hZβ : Z α = Z β :=
    hn β fun i hi ↦ hβ i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))
  have hval : α (Z α) = β (Z α) :=
    hβ (Z α) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
  rw [hval, hZβ]

/-- Indexing by a continuously computed number: if `k` is continuous and every fixed
index gives a continuous family, so does the varying index. -/
theorem continuous2_apply {σ : Type} {k : (ℕ → ℕ) → ℕ} {G : (ℕ → ℕ) → ℕ → σ}
    (hk : Continuous2 k)
    (hG : ∀ j, ∀ α : ℕ → ℕ, ∃ n : ℕ, ∀ β : ℕ → ℕ, (∀ i < n, α i = β i) → G α j = G β j) :
    ∀ α : ℕ → ℕ, ∃ n : ℕ, ∀ β : ℕ → ℕ, (∀ i < n, α i = β i) →
      G α (k α) = G β (k β) := by
  intro α
  obtain ⟨m, hm⟩ := hk α
  obtain ⟨n, hn⟩ := hG (k α) α
  refine ⟨Nat.max m n, fun β hβ ↦ ?_⟩
  have hkβ : k α = k β :=
    hm β fun i hi ↦ hβ i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))
  have hGβ : G α (k α) = G β (k α) :=
    hn β fun i hi ↦ hβ i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))
  rw [hGβ, hkβ]

/-! ## The logical relation -/

/-- **`Tracked τ X`**: the family `X` of type-`τ` objects, indexed by an oracle, is
continuous at base type and preserves trackedness under application. -/
def Tracked : (τ : Ty) → ((ℕ → ℕ) → τ.interp) → Prop
  | .unit, _ => True
  | .nat, X => Continuous2 X
  | .prod a b, X => Tracked a (fun α ↦ (X α).1) ∧ Tracked b (fun α ↦ (X α).2)
  | .arrow a b, X => ∀ Y, Tracked a Y → Tracked b (fun α ↦ X α (Y α))

/-- Indexing by a continuously computed number, at every finite type. -/
theorem tracked_apply_nat : (τ : Ty) → {k : (ℕ → ℕ) → ℕ} →
    {G : (ℕ → ℕ) → ℕ → τ.interp} → Continuous2 k →
    (∀ j, Tracked τ fun α ↦ G α j) → Tracked τ fun α ↦ G α (k α)
  | .unit, _, _, _, _ => trivial
  | .nat, _, _, hk, hG => continuous2_apply hk hG
  | .prod a b, _, _, hk, hG =>
      ⟨tracked_apply_nat a hk fun j ↦ (hG j).1, tracked_apply_nat b hk fun j ↦ (hG j).2⟩
  | .arrow _ b, _, _, hk, hG => fun Y hY ↦ tracked_apply_nat b hk fun j ↦ hG j Y hY

/-- The canonical values are tracked; `tiRec` returns them when the order test fails. -/
theorem tracked_dflt : (τ : Ty) → Tracked τ (fun _ ↦ τ.dfltVal)
  | .unit => trivial
  | .nat => continuous2_const 0
  | .prod a b => ⟨tracked_dflt a, tracked_dflt b⟩
  | .arrow _ b => fun _ _ ↦ tracked_dflt b

/-- An environment family is tracked when each variable's value is. -/
def TrackedEnv {Γ : List Ty} (E : (ℕ → ℕ) → Env Γ) : Prop :=
  ∀ (τ : Ty) (v : Var Γ τ), Tracked τ fun α ↦ E α τ v

variable [TIOrder]

/-- **Every System T term denotes a tracked family**, by induction on the term. -/
theorem eval_tracked {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) :
    ∀ (E : (ℕ → ℕ) → Env Γ), TrackedEnv E → Tracked τ fun α ↦ t.eval (E α) := by
  induction t with
  | var v => intro E hE; exact hE _ v
  | lam b ih =>
      intro E hE Y hY
      refine ih (fun α ↦ Env.cons (Y α) (E α)) ?_
      intro σ w
      cases w with
      | here => exact hY
      | there w => exact hE σ w
  | app f a ihf iha => intro E hE; exact ihf E hE _ (iha E hE)
  | star => intro E hE; trivial
  | pair a b iha ihb => intro E hE; exact ⟨iha E hE, ihb E hE⟩
  | fst t ih => intro E hE; exact (ih E hE).1
  | snd t ih => intro E hE; exact (ih E hE).2
  | zero => intro E hE; exact continuous2_const 0
  | succ t ih =>
      intro E hE
      exact continuous2_binop (fun x _ ↦ x + 1) (ih E hE) (continuous2_const 0)
  | add a b iha ihb =>
      intro E hE
      exact continuous2_binop (· + ·) (iha E hE) (ihb E hE)
  | prec a b iha ihb =>
      intro E hE
      exact continuous2_binop (fun x y ↦ if TIOrder.lt x y then 1 else 0)
        (iha E hE) (ihb E hE)
  | tiRec s n ihs ihn =>
      intro E hE
      refine tracked_apply_nat _ (ihn E hE) fun j ↦ ?_
      induction j using TIOrder.wf.induction with
      | _ x ihx =>
          have hEq : (fun α ↦ tiRecVal (s.eval (E α)) x)
              = fun α ↦ s.eval (E α) x (fun y _ ↦
                  if h : TIOrder.lt y x then tiRecVal (s.eval (E α)) y
                  else Ty.dfltVal _) := by
            funext α; rw [tiRecVal]
          rw [hEq]
          refine ihs E hE (fun _ ↦ x) (continuous2_const x) _ ?_
          intro Y hY U _
          show Tracked _ fun α ↦
            dite (TIOrder.lt (Y α) x)
              (fun _ ↦ tiRecVal (s.eval (E α)) (Y α))
              (fun _ ↦ Ty.dfltVal _)
          refine tracked_apply_nat _ (k := Y)
            (G := fun α y ↦ dite (TIOrder.lt y x)
              (fun _ ↦ tiRecVal (s.eval (E α)) y) (fun _ ↦ Ty.dfltVal _))
            hY fun y ↦ ?_
          by_cases hyx : TIOrder.lt y x
          · simp only [hyx, ↓reduceDIte]; exact ihx y hyx
          · simp only [hyx, ↓reduceDIte]; exact tracked_dflt _
  | recNat z s n ihz ihs ihn =>
      intro E hE
      refine tracked_apply_nat _ (ihn E hE) fun j ↦ ?_
      induction j with
      | zero => exact ihz E hE
      | succ k ihk => exact ihs E hE (fun _ ↦ k) (continuous2_const k) _ ihk

/-- **Every closed System T term of type `(ℕ → ℕ) → ℕ` denotes a continuous
functional.** -/
theorem eval_continuous2 (t : Tm [] (.arrow (.arrow .nat .nat) .nat)) :
    Continuous2 (t.eval Env.nil) :=
  eval_tracked t (fun _ ↦ Env.nil) (fun _ v ↦ nomatch v) (fun α ↦ α)
    (fun _ hZ ↦ continuous2_eval hZ)

end HAomega
