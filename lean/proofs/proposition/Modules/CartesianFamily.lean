import Target

namespace Cartesian
variable {V I : Type} {G : V → V → Prop}

def aut (G : V → V → Prop) (e : Equiv.Perm V) :=
  ∀ x y, G (e x) (e y) ↔ G x y

def vertex (G : V → V → Prop) :=
  ∀ x y, ∃ e, aut G e ∧ e x = y

def arcs (G : V → V → Prop) :=
  ∀ u v s t, G u v → G s t → ∃ e, aut G e ∧ e u = s ∧ e v = t

def primitive (G : V → V → Prop) :=
  ∀ R : V → V → Prop, Equivalence R →
    (∀ e, aut G e → ∀ x y, R (e x) (e y) ↔ R x y) →
      (∀ x y, R x y → x = y) ∨ (∀ x y, R x y)

def step (G : V → V → Prop) (x y : I → V) :=
  ∃ i, G (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j

theorem aut.mul {e f : Equiv.Perm V} (he : aut G e) (hf : aut G f) : aut G (e * f) :=
  fun x y => (he _ _).trans (hf x y)

theorem aut.inv {e : Equiv.Perm V} (he : aut G e) : aut G e.symm := by
  intro x y
  simpa using (he (e.symm x) (e.symm y)).symm

theorem step_irrefl (hl : ∀ x, ¬G x x) (x : I → V) : ¬ step G x x := by
  rintro ⟨i, h, -⟩
  exact hl _ h

def act (f : I → Equiv.Perm V) : Equiv.Perm (I → V) where
  toFun x i := f i (x i)
  invFun x i := (f i).symm (x i)
  left_inv x := funext fun i => (f i).symm_apply_apply (x i)
  right_inv x := funext fun i => (f i).apply_symm_apply (x i)

theorem act_aut {f : I → Equiv.Perm V} (hf : ∀ i, aut G (f i)) : aut (step G) (act f) := by
  intro x y
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i, (hf i _ _).mp hi, fun j hj => (f j).injective (h j hj)⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i, (hf i _ _).mpr hi, fun j hj => congrArg (f j) (h j hj)⟩

def roll (p : Equiv.Perm I) : Equiv.Perm (I → V) where
  toFun x i := x (p.symm i)
  invFun x i := x (p i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem roll_aut (p : Equiv.Perm I) : aut (step G) (roll p) := by
  intro x y
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨p.symm i, hi, fun j hj => ?_⟩
    have hp : p j ≠ i := fun he => hj (p.eq_symm_apply.mpr he)
    simpa [roll] using h (p j) hp
  · rintro ⟨i,hi,h⟩
    refine ⟨p i, by simpa [roll] using hi, fun j hj => ?_⟩
    exact h (p.symm j) (fun he => hj (p.symm_apply_eq.mp he))

theorem step_vertex (hv : vertex G) : vertex (step (I := I) G) := by
  intro x y
  choose f hf he using fun i => hv (x i) (y i)
  exact ⟨act f, act_aut hf, funext he⟩

theorem step_arcs (hv : vertex G) (ha : arcs G) : arcs (step (I := I) G) := by
  classical
  rintro x y s t ⟨i,hi,hi'⟩ ⟨j,hj,hj'⟩
  let p := Equiv.swap i j
  have hp : p.symm j = i := by simp [p]
  have ex (r : I) : ∃ e, aut G e ∧ e (x (p.symm r)) = s r ∧ e (y (p.symm r)) = t r := by
    by_cases h : r = j
    · subst r
      rw [hp]
      exact ha _ _ _ _ hi hj
    · rw [hi' _ (fun e => h (p.symm.injective (e.trans hp.symm))), hj' _ h]
      obtain ⟨e, he, eq⟩ := hv (x (p.symm r)) (s r)
      exact ⟨e, he, eq, eq⟩
  choose f hf hx hy using ex
  exact ⟨act f * roll p, (act_aut hf).mul (roll_aut p), funext hx, funext hy⟩

end Cartesian

namespace Cartesian
open Function
variable {I V : Type} {G : V → V → Prop}

def Moves (G : V → V → Prop) := ∃ e, aut G e ∧ ∃ x y, e x = x ∧ e y ≠ y

theorem separate (hp : primitive G) (hm : Moves G) (x y : V)
    (h : ∀ e, aut G e → (e x = x ↔ e y = y)) : x = y := by
  let R (u v : V) := ∀ e, aut G e → (e u = u ↔ e v = v)
  have eqv : Equivalence R :=
    ⟨fun _ _ _ => Iff.rfl, fun h e he => (h e he).symm,
     fun h k e he => (h e he).trans (k e he)⟩
  have fw (p : Equiv.Perm V) (h₁ : aut G p) (u v : V) (hr : R u v) : R (p u) (p v) := by
    intro e he
    have a := hr (p.symm * e * p) ((h₁.inv.mul he).mul h₁)
    simpa only [Equiv.Perm.mul_apply, Equiv.symm_apply_eq] using a
  have inv (p : Equiv.Perm V) (h₁ : aut G p) (u v : V) : R (p u) (p v) ↔ R u v := by
    refine ⟨fun hr => ?_, fw p h₁ u v⟩
    simpa using fw p.symm h₁.inv _ _ hr
  rcases hp R eqv inv with he | he
  · exact he x y h
  · obtain ⟨e, he', u, v, hu, hv⟩ := hm
    exact (hv ((he u v e he').mp hu)).elim

variable [DecidableEq I]

def localAct (i : I) (e : Equiv.Perm V) :=
  act (fun j => if j = i then e else Equiv.refl V)

theorem local_aut (i : I) {e : Equiv.Perm V} (he : aut G e) :
    aut (step G) (localAct i e) := by
  apply act_aut
  intro j
  split
  · exact he
  · exact fun _ _ => Iff.rfl

theorem local_eq (i : I) (e : Equiv.Perm V) (x : I → V) :
    localAct i e x = update x i (e (x i)) := by
  funext j
  by_cases h : j = i
  · subst j; simp [localAct, act]
  · simp [localAct, act, h]

variable {R : (I → V) → (I → V) → Prop}

def stable (G : V → V → Prop) (R : (I → V) → (I → V) → Prop) :=
  ∀ p, aut (step G) p → ∀ x y, R (p x) (p y) ↔ R x y

theorem fiber (hp : primitive G) (eqv : Equivalence R) (inv : stable G R)
    (x : I → V) (i : I) (v : V) (hne : v ≠ x i) (hr : R x (update x i v)) :
    ∀ a b, R (update x i a) (update x i b) := by
  let r (a b : V) := R (update x i a) (update x i b)
  have eqr : Equivalence r :=
    ⟨fun _ => eqv.refl _, fun h => eqv.symm h, fun h k => eqv.trans h k⟩
  have invr (e : Equiv.Perm V) (he : aut G e) (a b : V) : r (e a) (e b) ↔ r a b := by
    have q := inv _ (local_aut i he) (update x i a) (update x i b)
    simpa only [r, local_eq, update_self, update_idem] using q
  rcases hp r eqr invr with he | he
  · exact (hne (he (x i) v (by simpa only [r, update_eq_self] using hr)).symm).elim
  · exact he

theorem spread (hv : vertex G) (inv : stable G R)
    (x : I → V) (i : I) (h : ∀ a b, R (update x i a) (update x i b)) :
    ∀ y j v, R y (update y j v) := by
  intro y j v
  let p := Equiv.swap i j
  choose f hf hxy using fun l => hv (x (p.symm l)) (y l)
  let g := act f * roll p
  have hg : aut (step G) g := (act_aut hf).mul (roll_aut p)
  have hz (a : V) : g (update x i a) = update y j (f j a) := by
    funext l
    change f l (update x i a (p.symm l)) = _
    by_cases hl : l = j
    · subst l; simp [p]
    · have hne : p.symm l ≠ i := fun e => hl (by simpa [p] using p.symm_apply_eq.mp e)
      rw [update_of_ne hne, update_of_ne hl, hxy]
  have hh := (inv g hg _ _).mpr (h ((f j).symm (y j)) ((f j).symm v))
  simpa only [hz, Equiv.apply_symm_apply, update_eq_self] using hh

theorem all_updates [Fintype I] (eqv : Equivalence R)
    (h : ∀ x i v, R x (update x i v)) (x y : I → V) : R x y := by
  have aux (S : Finset I) : R x (fun i => if i ∈ S then y i else x i) := by
    induction S using Finset.induction_on with
    | empty => simpa using eqv.refl x
    | @insert i S _ ih =>
      apply eqv.trans ih
      have e : (fun j => if j ∈ insert i S then y j else x j) =
          update (fun j => if j ∈ S then y j else x j) i (y i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [hj]
      rw [e]
      apply h
  simpa using aux Finset.univ

theorem step_primitive [Fintype I] (hv : vertex G) (hp : primitive G) (hm : Moves G) :
    primitive (step (I := I) G) := by
  intro R eqv inv
  by_cases h : ∀ x i v, R x (update x i v) → v = x i
  · left
    have fixed (x y : I → V) (hxy : R x y) (i : I) (e : Equiv.Perm V) (he : aut G e)
        (hx : e (x i) = x i) : e (y i) = y i := by
      have hz := (inv _ (local_aut i he) _ _).mpr hxy
      rw [local_eq, local_eq, hx, update_eq_self] at hz
      exact h y i _ (eqv.trans (eqv.symm hxy) hz)
    intro x y hxy
    funext i
    exact separate hp hm _ _ fun e he =>
      ⟨fixed x y hxy i e he, fixed y x (eqv.symm hxy) i e he⟩
  · right
    push Not at h
    obtain ⟨x,i,v,hr,hne⟩ := h
    exact all_updates eqv (spread hv inv x i (fiber hp eqv inv x i v hne hr))

end Cartesian

namespace Cartesian
open Finset
open scoped Classical
variable {V Y Z : Type} {G : V → V → Prop}

def sharing (G : V → V → Prop) := ∃ u v t, u ≠ v ∧ G u t ∧ G v t

/-- Some pair with a common successor is separated by every nonconstant coloring. -/
theorem separated (hp : primitive G) (hs : sharing G)
    (c : V → Y) (hc : ∃ x y, c x ≠ c y) :
    ∃ u v t, c u ≠ c v ∧ G u t ∧ G v t := by
  by_contra! ho
  let R (u v : V) := ∀ e, aut G e → c (e u) = c (e v)
  have eqv : Equivalence R :=
    ⟨fun _ _ _ => rfl, fun h e he => (h e he).symm, fun h k e he => (h e he).trans (k e he)⟩
  have inv (p : Equiv.Perm V) (h : aut G p) (u v : V) : R (p u) (p v) ↔ R u v := by
    constructor
    · intro hr e he
      simpa using hr (e * p.symm) (he.mul h.inv)
    · exact fun hr e he => hr (e * p) (he.mul h)
  rcases hp R eqv inv with r|r
  · obtain ⟨u,v,t,huv,hu,hv⟩ := hs
    refine huv (r u v ?_)
    intro e he
    by_contra h
    exact ho _ _ (e t) h ((he _ _).mpr hu) ((he _ _).mpr hv)
  · obtain ⟨x,y,hxy⟩ := hc
    exact hxy (r x y (Equiv.refl V) (fun _ _ => Iff.rfl))

noncomputable def out [Fintype V] (G : V → V → Prop) (x : V) :=
  univ.filter (G x)

@[simp] theorem mem_out [Fintype V] {x y : V} : y ∈ out G x ↔ G x y := by simp [out]

def commonBound [Fintype V] (G : V → V → Prop) (M : ℕ) :=
  ∀ u v, u ≠ v → ((out G u) ∩ (out G v)).card ≤ M

theorem factor_bound [Fintype V] [Fintype Y] [Nontrivial Z] {M : ℕ}
    (hp : primitive G) (hs : sharing G) (hb : commonBound G M)
    (L : Y → Y → Prop) (R : Z → Z → Prop) (e : V ≃ Y × Z)
    (he : ∀ u v, G u v ↔ L (e u).1 (e v).1 ∧ R (e u).2 (e v).2) (y : Y) :
    (out L y).card ≤ M := by
  obtain ⟨z,z',hz⟩ := exists_pair_ne Z
  have diff : ∃ u v, (e u).2 ≠ (e v).2 :=
    ⟨e.symm (y,z), e.symm (y,z'), by simpa⟩
  obtain ⟨u,v,t,huv,hu,hv⟩ := separated hp hs (fun u => (e u).2) diff
  let a := e.symm (y,(e u).2)
  let b := e.symm (y,(e v).2)
  have hne : a ≠ b := by simpa [a,b]
  apply le_trans _ (hb a b hne)
  apply card_le_card_of_injOn (fun r => e.symm (r,(e t).2))
  · intro r hr
    have hy := mem_out.mp hr
    have hu' := ((he u t).mp hu).2
    have hv' := ((he v t).mp hv).2
    simp [a,b,he,hy,hu',hv']
  · intro r _ q _ h
    exact congrArg Prod.fst (e.symm.injective h)

theorem no_factor [Fintype V] [Fintype Y] [Fintype Z] [Nontrivial Y] [Nontrivial Z]
    {M : ℕ} (hp : primitive G) (hs : sharing G) (hb : commonBound G M)
    (x : V) (hx : M*M < (out G x).card) (L : Y → Y → Prop) (R : Z → Z → Prop)
    (e : V ≃ Y × Z) (he : ∀ u v, G u v ↔ L (e u).1 (e v).1 ∧ R (e u).2 (e v).2) : False := by
  have hl := factor_bound hp hs hb L R e he (e x).1
  have hr := factor_bound hp hs hb R L (e.trans (Equiv.prodComm Y Z))
    (fun u v => (he u v).trans and_comm) (e x).2
  apply hx.not_ge
  apply le_trans _ (Nat.mul_le_mul hl hr)
  rw [← card_product]
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro v hv
  exact mem_product.mpr ⟨mem_out.mpr ((he x v).mp (mem_out.mp hv)).1,
    mem_out.mpr ((he x v).mp (mem_out.mp hv)).2⟩

end Cartesian

namespace Cartesian
open Finset Function
open scoped Classical
variable {V I : Type} {G : V → V → Prop} {a b : V}
variable [DecidableEq I]

theorem step_sharing [Nontrivial I] (h : G a b) (hne : a ≠ b) :
    sharing (step (I := I) G) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let u (l : I) := update (fun _ : I => b) l a
  have link (l : I) : step G (u l) (fun _ => b) := by
    refine ⟨l, ?_, fun t ht => ?_⟩
    · simpa [u] using h
    · simp [u,ht]
  refine ⟨u i, u j, _, ?_, link i, link j⟩
  intro e
  have q := congrFun e i
  simp [u, hij, hne] at q

variable [Fintype I] [Fintype V]

theorem step_out (h : G a b) (hne : a ≠ b) :
    Fintype.card I ≤ (out (step G) (fun _ : I => a)).card := by
  rw [← card_univ]
  apply card_le_card_of_injOn (fun i => update (fun _ : I => a) i b)
  · intro i _
    rw [SetLike.mem_coe, mem_out]
    exact ⟨i, by simpa using h, fun j hj => update_of_ne hj _ _⟩
  · intro i _ j _ e
    by_contra hij
    have q := congrFun e i
    simp [hij, hne.symm] at q

theorem step_common (G : V → V → Prop) :
    commonBound (step (I := I) G) (2 * Fintype.card V) := by
  let : DecidableEq (I → V) := fun a b => Classical.propDecidable (a = b)
  intro u v huv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
  let line (x : I → V) := univ.image (update x i)
  have bound (x : I → V) : (line x).card ≤ Fintype.card V :=
    card_image_le.trans (card_univ.le)
  have mem (x y : I → V) (h : step G x y) (hne : y i ≠ x i) : y ∈ line x := by
    obtain ⟨j, -, hj⟩ := h
    have hij : i = j := by_contra fun h => hne (hj i h)
    subst j
    exact mem_image.mpr ⟨y i, mem_univ _, (eq_update_iff.mpr ⟨rfl,hj⟩).symm⟩
  have sub : out (step G) u ∩ out (step G) v ⊆ line u ∪ line v := by
    intro w hw
    obtain ⟨hu,hv⟩ := mem_inter.mp hw
    rw [mem_out] at hu hv
    by_cases e : w i = u i
    · exact mem_union_right _ (mem v w hv (e ▸ hi))
    · exact mem_union_left _ (mem u w hu e)
  rw [two_mul]
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (bound u) (bound v)))

end Cartesian

namespace Cartesian
open Finset Function Matrix
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {G : V → V → Prop}

def operator (G : V → V → Prop) (f : V → ℂ) (x : V) := ∑ y ∈ out G x, f y

def bad (G : V → V → Prop) :=
  ∃ f : V → ℂ, operator G (operator G f) = 0 ∧ operator G f ≠ 0

theorem op_matrix (G : V → V → Prop) (f : V → ℂ) :
    operator G f = (Matrix.of (fun x y => if G x y then (1 : ℂ) else 0)) *ᵥ f := by
  funext x
  simp [operator, out, Finset.sum_filter, Matrix.mulVec, dotProduct, ite_mul]

variable [Fintype I] [DecidableEq I]

theorem step_op (hl : ∀ x, ¬G x x) (f : (I → V) → ℂ) (x : I → V) :
    operator (step G) f x = ∑ i, ∑ z ∈ out G (x i), f (update x i z) := by
  let S : Finset (Σ _ : I, V) := univ.sigma fun i => out G (x i)
  let w (p : Σ _ : I, V) := update x p.1 p.2
  have spec (i : I) (z : V) : (⟨i,z⟩ : Σ _ : I, V) ∈ S ↔ G (x i) z := by
    simp [S]
  have eq : ∑ p ∈ S, f (w p) = ∑ y ∈ out (step G) x, f y := by
    apply Finset.sum_bij (fun p _ => w p)
    · rintro ⟨i,z⟩ hz
      apply mem_out.mpr
      exact ⟨i, by simpa only [w, update_self] using (spec i z).mp hz,
        fun j hj => update_of_ne hj z x⟩
    · rintro ⟨i,z⟩ hz ⟨j,y⟩ _ e
      have hij : i = j := by
        by_contra hn
        have he : z = x i := by simpa [w, hn] using congrFun e i
        exact hl _ (he ▸ (spec i z).mp hz)
      subst j
      have := update_injective x i (show update x i z = update x i y from e)
      subst y
      rfl
    · intro y hy
      obtain ⟨i,hi,h⟩ := mem_out.mp hy
      exact ⟨⟨i,y i⟩, (spec _ _).mpr hi, (eq_update_iff.mpr ⟨rfl,h⟩).symm⟩
    · intros; rfl
  unfold operator
  rw [← eq]
  exact Finset.sum_sigma _ _ _

def pureTensor (u : I → V → ℂ) (x : I → V) := ∏ i, u i (x i)

theorem tensor_op (hl : ∀ x, ¬G x x) (u : I → V → ℂ) (x : I → V) :
    operator (step G) (pureTensor u) x =
      ∑ i, operator G (u i) (x i) * ∏ j ∈ univ.erase i, u j (x j) := by
  rw [step_op hl]
  apply sum_congr rfl
  intro i _
  rw [operator, Finset.sum_mul]
  apply sum_congr rfl
  intro z _
  unfold pureTensor
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

theorem step_bad (hl : ∀ x, ¬G x x) (hb : bad G) (i : I) :
    bad (step (I := I) G) := by
  obtain ⟨f,hf,hn⟩ := hb
  let g := operator G f
  let u (j : I) := if j = i then f else g
  have eq : operator (step G) (pureTensor u) = pureTensor (fun _ => g) := by
    funext x
    rw [tensor_op hl, sum_eq_single i]
    · simp only [u, ↓reduceIte, pureTensor]
      rw [← Finset.mul_prod_erase _ (fun j => g (x j)) (mem_univ i)]
      congr 1
      exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]
    · intro j _ hj
      simp [u,hj,g,hf]
    · simp
  refine ⟨pureTensor u, ?_, ?_⟩
  · rw [eq]
    funext x
    rw [tensor_op hl]
    simp [g,hf]
  · rw [eq]
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
    intro e
    have h0 : (∏ _ : I, g v) = 0 := congrFun e (fun _ => v)
    exact prod_ne_zero_iff.mpr (fun _ _ => hv) h0

end
end Cartesian

namespace Cartesian
open Matrix Finset
open scoped Classical
variable {U V : Type} {G : V → V → Prop}

def pull (G : V → V → Prop) (e : U ≃ V) (u v : U) := G (e u) (e v)

def push (e : U ≃ V) (p : Equiv.Perm V) := (e.trans p).trans e.symm

theorem push_aut (e : U ≃ V) {p : Equiv.Perm V} (h : aut G p) :
    aut (pull G e) (push e p) := by
  intro u v
  simpa [pull,push] using h (e u) (e v)

theorem pull_vertex (e : U ≃ V) (h : vertex G) : vertex (pull G e) := by
  intro x y
  obtain ⟨p,hp,hxy⟩ := h (e x) (e y)
  exact ⟨push e p, push_aut e hp, by simp [push,hxy]⟩

theorem pull_arcs (e : U ≃ V) (h : arcs G) : arcs (pull G e) := by
  intro x y s t hx hs
  obtain ⟨p,hp,hxs,hyt⟩ := h (e x) (e y) (e s) (e t) hx hs
  exact ⟨push e p, push_aut e hp, by simp [push,hxs], by simp [push,hyt]⟩

theorem pull_primitive (e : U ≃ V) (h : primitive G) : primitive (pull G e) := by
  intro R hr hinv
  let S := pull R e.symm
  have hs : Equivalence S := ⟨fun _ => hr.refl _, fun he => hr.symm he,
    fun he hf => hr.trans he hf⟩
  have hi (p : Equiv.Perm V) (hp : aut G p) (x y : V) : S (p x) (p y) ↔ S x y := by
    simpa [S,pull,push] using hinv _ (push_aut e hp) (e.symm x) (e.symm y)
  rcases h S hs hi with he|he
  · left
    intro u v huv
    exact e.injective (he (e u) (e v) (by simpa [S,pull] using huv))
  · right
    intro u v
    simpa [S,pull] using he (e u) (e v)

variable [Fintype V] [Fintype U]

theorem pull_op (e : U ≃ V) (f : V → ℂ) :
    operator (pull G e) (f ∘ e) = operator G f ∘ e := by
  funext x
  simp only [operator, out, sum_filter, Function.comp_apply, pull]
  exact e.sum_comp (fun y => if G (e x) y then f y else 0)

theorem pull_bad (e : U ≃ V) (h : bad G) : bad (pull G e) := by
  obtain ⟨f,hf,hn⟩ := h
  refine ⟨f ∘ e, ?_, ?_⟩
  · rw [pull_op, pull_op, hf]; rfl
  · rw [pull_op]
    intro h0
    apply hn
    funext y
    simpa using congrFun h0 (e.symm y)

theorem obstruct [DecidableEq V] (hb : bad G)
    (A : Matrix V V ℂ) (ha : ∀ u v, A u v = if G u v then 1 else 0)
    (P D : Matrix V V ℂ) (hp : IsUnit P) (hd : ∀ u v, u ≠ v → D u v = 0)
    (he : A * P = P * D) : False := by
  have heq : A = Matrix.of (fun u v => if G u v then (1 : ℂ) else 0) := Matrix.ext ha
  have eqd : D = Matrix.diagonal (fun i => D i i) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h,hd i j h]
  obtain ⟨f,h2,h1⟩ := hb
  rw [op_matrix, op_matrix, ← heq] at h2
  rw [op_matrix, ← heq] at h1
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr hp
  obtain ⟨v,rfl⟩ := (Matrix.linearIndependent_row_iff_isUnit.mpr hp).mulVec_surjective f
  have move (x : V → ℂ) : A *ᵥ (P *ᵥ x) = P *ᵥ (D *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, he, Matrix.mulVec_mulVec]
  rw [move, move] at h2
  rw [move] at h1
  have h : D *ᵥ (D *ᵥ v) = 0 := inj (h2.trans (Matrix.mulVec_zero P).symm)
  apply h1
  rw [← Matrix.mulVec_zero P]
  apply congrArg P.mulVec
  rw [eqd] at h ⊢
  funext i
  have q := congrFun h i
  simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at q ⊢
  rcases mul_eq_zero.mp q with e|e
  · rw [e,zero_mul]
  · exact e

end Cartesian
