import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ vertexBound : ℕ,
      ∃ (n : ℕ) (arc : Fin n → Fin n → Prop),
        let isAutomorphism (e : Equiv.Perm (Fin n)) : Prop :=
          ∀ u v, arc (e u) (e v) ↔ arc u v
        let A : Matrix (Fin n) (Fin n) ℂ :=
          fun u v => if arc u v then 1 else 0
        vertexBound < n ∧
        (∀ u, ¬ arc u u) ∧
        (∀ u v, ∃ e : Equiv.Perm (Fin n), isAutomorphism e ∧ e u = v) ∧
        (∀ R : Fin n → Fin n → Prop,
          Equivalence R →
          (∀ (e : Equiv.Perm (Fin n)), isAutomorphism e →
            ∀ u v, R (e u) (e v) ↔ R u v) →
          (∀ u v, R u v → u = v) ∨ (∀ u v, R u v)) ∧
        (∀ u v s t, arc u v → arc s t →
          ∃ e : Equiv.Perm (Fin n), isAutomorphism e ∧ e u = s ∧ e v = t) ∧
        (¬ ∃ P D : Matrix (Fin n) (Fin n) ℂ,
          IsUnit P ∧ (∀ u v, u ≠ v → D u v = 0) ∧ A * P = P * D) ∧
        (∀ r s : ℕ, 1 < r → 1 < s →
          ∀ (leftArc : Fin r → Fin r → Prop) (rightArc : Fin s → Fin s → Prop),
            (∀ u, ¬ leftArc u u) →
            (∀ v, ¬ rightArc v v) →
            ¬ ∃ e : Fin n ≃ (Fin r × Fin s),
              ∀ u v, arc u v ↔ leftArc (e u).1 (e v).1 ∧ rightArc (e u).2 (e v).2)
