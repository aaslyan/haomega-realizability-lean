/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import HAomega.Soundness
public import HAomega.Continuity

/-!
# The zero test is true and not derivable

No continuous type-2 functional decides whether its argument is identically zero: at
the zero sequence, any proposed modulus `m` is defeated by the sequence that is `1` at
`m` and `0` elsewhere. Hence no closed System T term decides it (`not_decides_zero`).

A derivation of `zeroTest` would, by soundness, have a closed term as realizer, and
the first component of that realizer decides whether its argument is zero. So
HA^ω + TI(≺) does not derive `zeroTest` (`zeroTest_not_derivable`), for any decidable
well-founded order `≺`, although `zeroTest` is true (`zeroTest_interp`).
-/

-- `TIOrder` has no parameters on purpose: every theorem holds for an arbitrary
-- order, so it is assumed locally, never declared as a global instance.
set_option linter.concreteInstances false

@[expose] public section

namespace HAomega

/-- No continuous type-2 functional decides whether its argument is identically
zero. -/
theorem not_continuous2_decides_zero {G : (ℕ → ℕ) → ℕ} (hG : Continuous2 G) :
    ¬ ∀ α : ℕ → ℕ, (G α = 0 ↔ ∀ k, α k = 0) := by
  intro h
  obtain ⟨m, hm⟩ := hG (fun _ ↦ 0)
  have h0 : G (fun _ ↦ 0) = 0 := (h _).2 fun _ ↦ rfl
  have hβ : G (fun i ↦ if i = m then 1 else 0) = 0 := by
    rw [← hm _ (fun i hi ↦ by simp [Nat.ne_of_lt hi])]
    exact h0
  have hm1 := (h _).1 hβ m
  simp at hm1

variable [TIOrder]

/-- **Soundness at type 2, with continuity**: a closed derivation of a formula whose
realizers have type `(ℕ → ℕ) → ℕ` has a continuous realizer. -/
theorem soundness_continuous2 {φ : Formula [] (.arrow (.arrow .nat .nat) .nat)}
    (D : Deriv Ctx.nil φ) : ∃ F : (ℕ → ℕ) → ℕ, Continuous2 F ∧ MR φ Env.nil F := by
  obtain ⟨t, ht⟩ := soundness_closed D
  exact ⟨t.eval Env.nil, eval_continuous2 t, ht⟩

/-- **No closed System T term decides whether its argument is identically zero.** -/
theorem not_decides_zero (t : Tm [] (.arrow (.arrow .nat .nat) .nat)) :
    ¬ ∀ α : ℕ → ℕ, (t.eval Env.nil α = 0 ↔ ∀ k, α k = 0) :=
  not_continuous2_decides_zero (eval_continuous2 t)

/-- **The zero test is true.** -/
theorem zeroTest_interp : zeroTest.interp Env.nil := by
  intro f
  by_cases hf : ∀ k, f k = 0
  · exact ⟨0, fun _ ↦ hf, fun _ ↦ rfl⟩
  · exact ⟨1, fun h ↦ absurd h Nat.one_ne_zero, fun h ↦ absurd h hf⟩

/-- **HA^ω + TI(≺) does not derive the zero test.** -/
theorem zeroTest_not_derivable (D : Deriv Ctx.nil zeroTest) : False := by
  obtain ⟨t, ht⟩ := soundness_closed D
  have hdec : ∀ α : ℕ → ℕ, ((t.eval Env.nil α).1 = 0 ↔ ∀ k, α k = 0) := by
    intro α
    have h := ht α
    exact ⟨fun h0 k ↦ h.1 () h0 k, fun hall ↦ h.2 (fun _ ↦ ()) hall⟩
  have hcont : Continuous2 fun α ↦ (t.eval Env.nil α).1 :=
    (eval_tracked t (fun _ ↦ Env.nil) (fun _ v ↦ nomatch v) (fun α ↦ α)
      (fun _ hZ ↦ continuous2_eval hZ)).1
  exact not_continuous2_decides_zero hcont hdec

end HAomega
