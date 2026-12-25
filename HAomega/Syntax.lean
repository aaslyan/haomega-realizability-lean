/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import HAomega.Statement

/-!
# System T: the substitution lemmas

Renaming and substitution commute with evaluation. These are what the soundness proof
consumes for `∀`-elimination, `∃`-introduction, induction and Leibniz's rule.
-/

-- `TIOrder` has no parameters on purpose: every theorem holds for an arbitrary
-- order, so it is assumed locally, never declared as a global instance.
set_option linter.concreteInstances false

@[expose] public section

namespace HAomega

variable [TIOrder]

/-- Renaming commutes with evaluation. -/
theorem Tm.eval_rename {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) :
    ∀ {Δ : List Ty} (ρ : Ren Γ Δ) (e : Env Δ),
      (t.rename ρ).eval e = t.eval (fun _ v ↦ e _ (ρ _ v)) := by
  induction t with
  | var v => intros; rfl
  | lam t ih =>
      intro Δ ρ e
      funext x
      simp only [Tm.rename, Tm.eval]
      rw [ih ρ.ext (Env.cons x e)]
      congr 1
      funext σ v
      cases v <;> rfl
  | app f a ihf iha => intro Δ ρ e; simp only [Tm.rename, Tm.eval, ihf, iha]
  | star => intros; rfl
  | pair a b iha ihb => intro Δ ρ e; simp only [Tm.rename, Tm.eval, iha, ihb]
  | fst t ih => intro Δ ρ e; simp only [Tm.rename, Tm.eval, ih]
  | snd t ih => intro Δ ρ e; simp only [Tm.rename, Tm.eval, ih]
  | zero => intros; rfl
  | succ t ih => intro Δ ρ e; simp only [Tm.rename, Tm.eval, ih]
  | add a b iha ihb => intro Δ ρ e; simp only [Tm.rename, Tm.eval, iha, ihb]
  | recNat z sc n ihz ihs ihn =>
      intro Δ ρ e; simp only [Tm.rename, Tm.eval, ihz, ihs, ihn]
  | prec a b iha ihb => intro Δ ρ e; simp only [Tm.rename, Tm.eval, iha, ihb]
  | tiRec sc n ihs ihn => intro Δ ρ e; simp only [Tm.rename, Tm.eval, ihs, ihn]

/-- Weakening a term and evaluating in an extended environment is evaluating in the
original one. -/
theorem Tm.eval_wk {Γ : List Ty} {σ τ : Ty} (t : Tm Γ τ) (x : σ.interp)
    (e : Env Γ) : (t.rename (Ren.wk σ)).eval (Env.cons x e) = t.eval e := by
  have h : (fun (τ' : Ty) (v : Var Γ τ') ↦ Env.cons x e τ' (Ren.wk σ τ' v)) = e := by
    funext τ' v; rfl
  rw [Tm.eval_rename, h]

/-- Substitution commutes with evaluation. -/
theorem Tm.eval_subst {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) :
    ∀ {Δ : List Ty} (s : Sub Γ Δ) (e : Env Δ),
      (t.subst s).eval e = t.eval (fun _ v ↦ (s _ v).eval e) := by
  induction t with
  | var v => intros; rfl
  | lam t ih =>
      intro Δ s e
      funext x
      simp only [Tm.subst, Tm.eval]
      rw [ih s.ext (Env.cons x e)]
      congr 1
      funext σ v
      cases v with
      | here => rfl
      | there v => exact Tm.eval_wk (s _ v) x e
  | app f a ihf iha => intro Δ s e; simp only [Tm.subst, Tm.eval, ihf, iha]
  | star => intros; rfl
  | pair a b iha ihb => intro Δ s e; simp only [Tm.subst, Tm.eval, iha, ihb]
  | fst t ih => intro Δ s e; simp only [Tm.subst, Tm.eval, ih]
  | snd t ih => intro Δ s e; simp only [Tm.subst, Tm.eval, ih]
  | zero => intros; rfl
  | succ t ih => intro Δ s e; simp only [Tm.subst, Tm.eval, ih]
  | add a b iha ihb => intro Δ s e; simp only [Tm.subst, Tm.eval, iha, ihb]
  | recNat z sc n ihz ihs ihn =>
      intro Δ s e; simp only [Tm.subst, Tm.eval, ihz, ihs, ihn]
  | prec a b iha ihb => intro Δ s e; simp only [Tm.subst, Tm.eval, iha, ihb]
  | tiRec sc n ihs ihn => intro Δ s e; simp only [Tm.subst, Tm.eval, ihs, ihn]

/-- Single substitution commutes with evaluation. -/
theorem Tm.eval_subst1 {Γ : List Ty} {a τ : Ty} (t : Tm (a :: Γ) τ)
    (u : Tm Γ a) (e : Env Γ) :
    (t.subst1 u).eval e = t.eval (Env.cons (u.eval e) e) := by
  rw [Tm.subst1, Tm.eval_subst]
  congr 1
  funext σ v
  cases v <;> rfl

end HAomega
