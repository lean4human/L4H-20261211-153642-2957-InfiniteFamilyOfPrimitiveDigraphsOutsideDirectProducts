import Target
import Seed
import CartesianFamily

open Cartesian

/-- Large Cartesian powers of the seed satisfy the direct-product exclusion. -/
theorem Cartesian.family {V : Type} [Fintype V] (G : V → V → Prop)
    (hl : ∀ x, ¬ G x x) (hv : vertex G) (hp : primitive G) (hm : Moves G)
    (ha : arcs G) (hb : bad G) (a b : V) (hab : G a b) : wishpool_target_prop := by
  classical
  intro B
  let M := 2 * Fintype.card V
  let k := M*M + B + 2
  have hk : 2 ≤ k := by dsimp [k]; omega
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  let W := Fin k → V
  let H : W → W → Prop := step G
  let n := Fintype.card W
  let e : Fin n ≃ W := (Fintype.equivFin W).symm
  have hn : a ≠ b := by intro h; subst b; exact hl a hab
  let x : W := fun _ => a
  have hout : k ≤ (out H x).card := by
    simpa only [Fintype.card_fin] using step_out (I := Fin k) hab hn
  have hsize : B < n := lt_of_lt_of_le (show B < k by dsimp [k]; omega)
    (hout.trans (Finset.card_le_univ _))
  have pp : primitive H := step_primitive hv hp hm
  have sh : sharing H := step_sharing hab hn
  have bd : commonBound H M := step_common G
  have big : M*M < (out H x).card :=
    lt_of_lt_of_le (show M*M < k by dsimp [k]; omega) hout
  refine ⟨n, pull H e, ?_⟩
  intro isAut A
  refine ⟨hsize, fun u => step_irrefl hl (e u), pull_vertex e (step_vertex hv),
    pull_primitive e pp, pull_arcs e (step_arcs hv ha), ?_, ?_⟩
  · rintro ⟨P,D,hP,hD,hAP⟩
    exact obstruct (pull_bad e (step_bad hl hb (⟨0, by omega⟩ : Fin k))) A
      (fun _ _ => rfl) P D hP hD hAP
  · rintro r s hr hs L R _ _ ⟨q,hq⟩
    let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
    let : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
    apply no_factor pp sh bd x big L R (e.symm.trans q)
    intro u v
    simpa [pull] using hq (e.symm u) (e.symm v)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine Cartesian.family aef3Arc aef3Arc_irrefl aef3VertexTransitive ?_ ?_
    aef3ArcTransitive ?_ (1,1) (aef3H,aef3H⁻¹) ?_
  · intro R hr hi
    rcases aef3OnlyTrivialPartitions ⟨R,hr⟩ hi with h|h
    · exact Or.inl fun x y => (h x y).mp
    · exact Or.inr h
  · refine ⟨aef3Psi, aef3Psi_isAut, (1,1), (aef3H,1), by simp [aef3Psi], ?_⟩
    intro q
    apply aef3H_ne_one
    simpa [aef3Psi] using (congrArg Prod.fst q).symm
  · obtain ⟨f,hf,hn⟩ := aef3_seed_vector
    refine ⟨f,?_,?_⟩
    · rw [op_matrix, op_matrix]
      exact hf
    · rw [op_matrix]
      exact hn
  · simp only [aef3Arc, inv_one, mul_one]
    exact Or.inl ⟨⟨1,by simp⟩,rfl⟩
