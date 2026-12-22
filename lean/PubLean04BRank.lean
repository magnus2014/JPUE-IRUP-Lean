import PubLean04BIsolation

namespace PubLean04B
open Finset
open scoped BigOperators

def RowKernelZero (U : Fin 6 → Finset R) : Prop :=
  ∀ y : R → ℚ, (∀ i, ∑ r∈U i, y r = 0) → y=0

def rowRelation (A B : Finset R) (r : R) : ℚ :=
  3*((if r∈A then 1 else 0)+(if r∈B then 1 else 0)-2*(if r∈A∩B then 1 else 0))-2

lemma sum_indicator (A C : Finset R) :
    (∑ r∈C, if r∈A then (1:ℚ) else 0) = ((C∩A).card:ℚ) := by
  rw [←Finset.sum_filter]
  have he : C.filter (fun r => r∈A)=C∩A := by ext r; simp
  rw [he]
  simp

lemma rowRelation_sum (A B C : Finset R) :
    (∑ r∈C, rowRelation A B r) =
    3*(((C∩A).card:ℚ)+((C∩B).card:ℚ)-2*((C∩(A∩B)).card:ℚ))-2*(C.card:ℚ) := by
  unfold rowRelation
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_indicator,sum_indicator,sum_indicator]
  simp [Finset.sum_const,nsmul_eq_mul]
  ring

lemma rowRelation_nonzero (A B : Finset R) (r:R) : rowRelation A B r ≠ 0 := by
  by_cases ha:r∈A <;> by_cases hb:r∈B <;> simp [rowRelation,ha,hb] <;> norm_num

/-- Two isolated triplets yield a nonzero row relation with entries 1 and -2.
    No graph component or cycle argument is needed. -/
theorem two_isolates_row_relation (U : Fin 6 → Finset R) (x : Fin 6 → ℚ)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (pos : ∀ i, 0 < x i) (rows : ∀ r, mass x (row U r)=1)
    (gram : ∀ i, 2*x i + mass x (neigh U i)=1)
    {i j : Fin 6} (hne : i≠j) (hi:neigh U i=∅) (hj:neigh U j=∅) :
    ∃ y : R → ℚ, y≠0 ∧ ∀ k, ∑ r∈U k,y r=0 := by
  let y := rowRelation (U i) (U j)
  have hc := isolated_intersection U card inj meet hne hi
  have hc' : (U j ∩ U i).card = 1 := by rw [inter_comm]; exact hc
  have hx := (isolated_iff_half U x pos gram i).mp hi
  have hx' := (isolated_iff_half U x pos gram j).mp hj
  refine ⟨y,?_,?_⟩
  · intro he
    have hz := congrFun he 0
    exact rowRelation_nonzero (U i) (U j) 0 hz
  · intro k
    unfold y
    rw [rowRelation_sum]
    by_cases hki : k=i
    · subst k
      simp [card,hc,←Finset.inter_assoc]
      norm_num
    · by_cases hkj : k=j
      · subst k
        have hI : U j ∩ (U i ∩ U j)=U i∩U j := by ext r; simp
        rw [hI,inter_self,card,hc',hc]
        norm_num
      · have hkA : (U k ∩ U i).card=1 := by rw [inter_comm]; exact isolated_intersection U card inj meet (Ne.symm hki) hi
        have hkB : (U k ∩ U j).card=1 := by rw [inter_comm]; exact isolated_intersection U card inj meet (Ne.symm hkj) hj
        have hnone : U k ∩ (U i∩U j)=∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro r hr
          obtain ⟨hrk,hri,hrj⟩ := Finset.mem_inter.mp hr |>.imp_right Finset.mem_inter.mp
          exact common_row_excludes_third U x pos rows hne hki hkj hx hx' r hri hrj hrk
        rw [hkA,hkB,hnone,card_empty,card]
        norm_num

theorem no_isolates_of_row_rank (U : Fin 6 → Finset R) (x : Fin 6 → ℚ)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (pos : ∀ i, 0 < x i) (rows : ∀ r, mass x (row U r)=1)
    (gram : ∀ i, 2*x i + mass x (neigh U i)=1)
    (rank : RowKernelZero U) (i : Fin 6) : (neigh U i).Nonempty := by
  by_contra hn
  have hi := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨j,hji,hj⟩ := isolate_forces_second U x card inj meet pos rows gram i hi
  obtain ⟨y,hy,hker⟩ := two_isolates_row_relation U x card inj meet pos rows gram (Ne.symm hji) hi hj
  exact hy (rank y hker)

/-- With no isolates and weighted degree two, each degree is one. -/
lemma matching_of_no_isolates (U : Fin 6 → Finset R) (x : Fin 6 → ℚ)
    (pos : ∀ i, 0 < x i) (total : mass x univ=2)
    (gram : ∀ i, 2*x i + mass x (neigh U i)=1)
    (hne : ∀ i, (neigh U i).Nonempty) (i : Fin 6) : (neigh U i).card=1 := by
  have hsum := weighted_degree_sum U x total gram
  norm_num at hsum
  have hzero : (∑ j : Fin 6, (((neigh U j).card:ℚ)-1)*x j)=0 := by
    simp_rw [sub_mul,one_mul,Finset.sum_sub_distrib]
    change _ - mass x univ = 0
    rw [hsum,total]
    norm_num
  have hnon (j : Fin 6) : 0 ≤ (((neigh U j).card:ℚ)-1)*x j := by
    have hd : 1 ≤ (neigh U j).card := card_pos.mpr (hne j)
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) (pos j).le
  have hi : (((neigh U i).card:ℚ)-1)*x i=0 := by
    have hle : (((neigh U i).card:ℚ)-1)*x i ≤ (∑ j : Fin 6, (((neigh U j).card:ℚ)-1)*x j) :=
      single_le_sum (fun j _ => hnon j) (mem_univ i)
    linarith [hnon i]
  rcases mul_eq_zero.mp hi with h|h
  · have hh : ((neigh U i).card:ℚ)=1 := sub_eq_zero.mp h
    exact_mod_cast hh
  · exact False.elim ((ne_of_gt (pos i)) h)

lemma matching_uniform {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ)
    (gram : ∀ i, 2*x i + mass x (neigh U i)=1)
    (hmatch : ∀ i, (neigh U i).card=1) (i : Fin n) : x i=1/3 := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (hmatch i)
  have hmem : j∈neigh U i := by rw [hj]; simp
  have hback : i∈neigh U j := (neigh_symm U i j).mp hmem
  have hj' : neigh U j={i} := by
    symm
    exact Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hback) (by simp [hmatch])
  have hi := gram i
  have hjg := gram j
  rw [hj] at hi
  rw [hj'] at hjg
  simp [mass] at hi hjg
  linarith

theorem peripheral_six_weights (U : Fin 6 → Finset R) (x : Fin 6 → ℚ)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (pos : ∀ i, 0 < x i) (total : mass x univ=2)
    (rows : ∀ r, mass x (row U r)=1) (rank : RowKernelZero U) :
    (∀ i, (neigh U i).card=1) ∧ x=(fun _=>1/3) := by
  have gram : ∀ i, 2*x i + mass x (neigh U i)=1 := gram_equation U x card inj meet total rows
  have hn := no_isolates_of_row_rank U x card inj meet pos rows gram rank
  have hm := matching_of_no_isolates U x pos total gram hn
  exact ⟨hm,funext (matching_uniform U x gram hm)⟩

end PubLean04B
