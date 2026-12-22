import PubLean03

/-! PUB-LEAN-04A, phase 1: transfer from genuine row independence to a
balanced graph kernel, and exclusion of two disjoint signed bipartite blocks.
A block need not be connected; a bipartite connected component is a special case. -/
namespace PubLean03
open Finset

def PairKernel (B R : Finset E) (z : V → ℚ) : Prop :=
  ∀ e ∈ B ∪ R, mass z e = 0

def BalancedKernelZero (B R : Finset E) : Prop :=
  ∀ z : V → ℚ, mass z univ = 0 → PairKernel B R z → z = 0

lemma row_kernel_of_graph (A : System)
    (even : ∀ r ∈ A, (r.1.card = 2 ∧ r.2 = 1) ∨ (r.1.card = 4 ∧ r.2 = 2))
    (z : V → ℚ) (total : mass z univ = 0) (hk : PairKernel (blueEdges A) (redEdges A) z) :
    ∀ r ∈ A, mass z r.1 = 0 := by
  intro r hr
  rcases even r hr with ⟨_,hb⟩|⟨_,hb⟩
  · have he : r.1 ∈ blueEdges A := Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,hb⟩,rfl⟩
    exact hk r.1 (Finset.mem_union.mpr (Or.inl he))
  · have he : r.1ᶜ ∈ redEdges A := Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,hb⟩,rfl⟩
    have hz := hk r.1ᶜ (Finset.mem_union.mpr (Or.inr he))
    have hsum := Finset.sum_add_sum_compl r.1 z
    change mass z r.1 + mass z r.1ᶜ = mass z univ at hsum
    linarith

/-- The balanced kernel of the incidence graph is zero by the rank of the
original covering rows, not by an additional graph assumption. -/
theorem graph_balanced_kernel_zero (A : System) (acard : A.card = 6)
    (x : V → ℚ) (tight : Tight x A) (rank : FullRowRank A)
    (even : ∀ r ∈ A, (r.1.card = 2 ∧ r.2 = 1) ∨ (r.1.card = 4 ∧ r.2 = 2)) :
    BalancedKernelZero (blueEdges A) (redEdges A) := by
  intro z ht hk
  have hz := row_kernel_of_graph A even z ht hk
  have hshift : Tight (fun i => x i + z i) A := by
    intro r hr
    unfold mass
    rw [Finset.sum_add_distrib]
    change mass x r.1 + mass z r.1 = (r.2 : ℚ)
    rw [tight r hr,hz r hr,add_zero]
  have he := rank_unique_solution A acard rank x tight (fun i => x i + z i) hshift
  funext i
  have eq := congrFun he i
  change x i + z i = x i at eq
  change z i = 0
  linarith

/-- Two disjointly supported nonzero graph-kernel vectors cannot exist. -/
theorem kernel_support_rigidity (B R : Finset E) (rank : BalancedKernelZero B R)
    (u v : V → ℚ) (hu : PairKernel B R u) (hv : PairKernel B R v)
    (disj : ∀ i, u i = 0 ∨ v i = 0) : u = 0 ∨ v = 0 := by
  by_cases u0 : mass u univ = 0
  · exact Or.inl (rank u u0 hu)
  · let z : V → ℚ := fun i => mass v univ * u i - mass u univ * v i
    have zmass (s : E) : mass z s = mass v univ * mass u s - mass u univ * mass v s := by
      simp [mass,z,Finset.sum_sub_distrib,Finset.mul_sum]
    have ztotal : mass z univ = 0 := by rw [zmass]; ring
    have zkernel : PairKernel B R z := by
      intro e he
      rw [zmass,hu e he,hv e he,mul_zero,mul_zero,sub_zero]
    have z0 := rank z ztotal zkernel
    right
    funext i
    rcases disj i with h|h
    · have hzi := congrFun z0 i
      change mass v univ * u i - mass u univ * v i = 0 at hzi
      rw [h,mul_zero,zero_sub,neg_eq_zero] at hzi
      exact (mul_eq_zero.mp hzi).resolve_left u0
    · exact h

/-- A signed bipartite block is a nonempty union of closed bipartite components:
all edges either miss the block or join its two sides. -/
def BipBlock (B R : Finset E) (P N : E) : Prop :=
  Disjoint P N ∧ (P ∪ N).Nonempty ∧
  ∀ e ∈ B ∪ R, Disjoint e (P ∪ N) ∨ ∃ u ∈ P, ∃ v ∈ N, e = {u,v}

def indicator (P N : E) (i : V) : ℚ := if i ∈ P then 1 else if i ∈ N then -1 else 0

lemma indicator_nonzero (B R : Finset E) (P N : E) (h : BipBlock B R P N) : indicator P N ≠ 0 := by
  intro hz
  obtain ⟨i,hi⟩ := h.2.1
  rcases Finset.mem_union.mp hi with hp|hn
  · have hz' := congrFun hz i
    simp [indicator,hp] at hz'
  · have hp : i ∉ P := fun hin => (Finset.disjoint_left.mp h.1) hin hn
    have hz' := congrFun hz i
    simp [indicator,hp,hn] at hz'

lemma indicator_pair_kernel (B R : Finset E) (P N : E) (h : BipBlock B R P N) :
    PairKernel B R (indicator P N) := by
  intro e he
  rcases h.2.2 e he with hd|⟨u,hu,v,hv,rfl⟩
  · unfold mass
    apply Finset.sum_eq_zero
    intro i hi
    have hn : i ∉ P ∪ N := Finset.disjoint_left.mp hd hi
    have hp : i ∉ P := fun hp => hn (Finset.mem_union_left _ hp)
    have hN : i ∉ N := fun hN => hn (Finset.mem_union_right _ hN)
    simp [indicator,hp,hN]
  · have hvP : v ∉ P := fun hp => (Finset.disjoint_left.mp h.1) hp hv
    have hne : u ≠ v := fun eq => hvP (eq ▸ hu)
    simp [mass,Finset.sum_pair hne,indicator,hu,hv,hvP]

lemma disjoint_indicators (P N Q M : E) (hd : Disjoint (P ∪ N) (Q ∪ M)) :
    ∀ i, indicator P N i = 0 ∨ indicator Q M i = 0 := by
  intro i
  by_cases h : i ∈ P ∪ N
  · right
    have hh := Finset.disjoint_left.mp hd h
    have hQ : i ∉ Q := fun hQ => hh (Finset.mem_union_left _ hQ)
    have hM : i ∉ M := fun hM => hh (Finset.mem_union_right _ hM)
    simp [indicator,hQ,hM]
  · left
    have hP : i ∉ P := fun hP => h (Finset.mem_union_left _ hP)
    have hN : i ∉ N := fun hN => h (Finset.mem_union_right _ hN)
    simp [indicator,hP,hN]

/-- No two disjoint nonempty closed bipartite blocks. In particular there
cannot be two distinct bipartite connected components (including isolates). -/
theorem no_two_bip_blocks (B R : Finset E) (rank : BalancedKernelZero B R)
    (P N Q M : E) (h1 : BipBlock B R P N) (h2 : BipBlock B R Q M) :
    ¬ Disjoint (P ∪ N) (Q ∪ M) := by
  intro hd
  have h := kernel_support_rigidity B R rank _ _ (indicator_pair_kernel B R P N h1)
    (indicator_pair_kernel B R Q M h2) (disjoint_indicators P N Q M hd)
  exact h.elim (indicator_nonzero B R P N h1) (indicator_nonzero B R Q M h2)

/-- Rank bridge for the original central residual covering problem, using
exactly the same data and hypotheses as the generic reduction in LEAN-03. -/
theorem central_graph_balanced_kernel (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (A : System) (acard : A.card = 6) (tight : Tight x A)
    (eachRejects : ∀ r ∈ A, ∃ T : E, T.card = 3 ∧ ¬ RowGood T r)
    (rank : FullRowRank A) (bad : NoTriplet A) :
    BalancedKernelZero (blueEdges A) (redEdges A) := by
  apply graph_balanced_kernel_zero A acard x tight rank
  have useful : ∀ r ∈ A, Useful r := fun r hr => useful_of_tight_triplet_rejected x hx total r (tight r hr) (eachRejects r hr)
  exact central_obstruction_all_even_full_rank x hx total A acard tight useful rank bad

end PubLean03

/- Axiomatic dependency audit. -/
#print axioms PubLean03.row_kernel_of_graph
#print axioms PubLean03.graph_balanced_kernel_zero
#print axioms PubLean03.kernel_support_rigidity
#print axioms PubLean03.indicator_nonzero
#print axioms PubLean03.indicator_pair_kernel
#print axioms PubLean03.disjoint_indicators
#print axioms PubLean03.no_two_bip_blocks
#print axioms PubLean03.central_graph_balanced_kernel
#check PubLean03.no_two_bip_blocks
#check PubLean03.central_graph_balanced_kernel
