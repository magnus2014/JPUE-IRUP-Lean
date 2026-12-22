import PubLean05System
import PubLean05Peripheral
import PubLean04BUniversal

namespace PubLean05
open Finset
open scoped BigOperators

lemma forward_kernel {m n:ℕ} (A:Fin m→Finset (Fin n)) (rank:CoverKernel A)
    (card:∀ i,(forwardU A i).card=3) (v:Fin n→ℚ)
    (hk:∀ r,load (forwardU A) v r=0) : v=0 := by
  have h := load_sum (forwardU A) v univ
  simp [hk,card,←Finset.mul_sum] at h
  have ht : mass v univ=0 := by unfold mass; linarith
  apply rank v
  intro r
  have hh := hk r
  unfold load at hh
  rw [row_forward,mass_compl,ht] at hh
  linarith

lemma backward_kernel {m n:ℕ} (A:Fin m→Finset (Fin n)) (rank:CoverKernel A)
    (v:Fin n→ℚ) (hk:∀ r,load (backwardU A) v r=0) : v=0 := by
  apply rank v
  intro r
  have hh := hk r
  unfold load at hh
  rw [row_backward] at hh
  exact hh

lemma packing_injective {m n:ℕ} (U:Fin n→Finset (Fin m))
    (rank:∀ v:Fin n→ℚ,(∀ r,load U v r=0)→v=0) : Function.Injective U := by
  intro i j he
  by_contra hn
  let v : Fin n→ℚ := fun k=>(if k=i then 1 else 0)-(if k=j then 1 else 0)
  have hk (r:Fin m) : load U v r=0 := by
    have hh : i∈packRow U r ↔ j∈packRow U r := by simp [packRow,he]
    unfold load mass v
    rw [sum_sub_distrib]
    by_cases hi:i∈packRow U r
    · have hj := hh.mp hi
      simp [hi,hj]
    · have hj:j∉packRow U r := fun h=>hi (hh.mpr h)
      simp [hi,hj]
  have hz := congrFun (rank v hk) i
  simp [v,hn] at hz

lemma packing_weights {n:ℕ} (U:Fin n→Finset (Fin 6)) (z:Fin n→ℚ)
    (hlo:4≤n) (hhi:n≤6) (hz:Strict z) (total:mass z univ=2)
    (card:∀ i,(U i).card=3) (meet:∀ i j,i≠j → (U i∩U j).Nonempty)
    (rows:∀ r,load U z r=1)
    (rank:∀ v:Fin n→ℚ,(∀ r,load U v r=0)→v=0) :
    (n=4∨n=6) ∧ z=(fun _=>2/(n:ℚ)) := by
  have hi := packing_injective U rank
  have hc : n=4∨n=5∨n=6 := by omega
  rcases hc with h|h|h
  · subst n
    obtain ⟨_,hx⟩ := PubLean04B.peripheral_four_weights U z card hi meet (fun i=>(hz i).1) total rows
    exact ⟨Or.inl rfl,by rw [hx]; norm_num⟩
  · subst n
    exact False.elim (PubLean04B.peripheral_five_impossible U z card hi meet (fun i=>(hz i).1) total rows)
  · subst n
    obtain ⟨_,hx⟩ := PubLean04B.peripheral_six_weights_column_rank U z card hi meet (fun i=>(hz i).1) total rows rank
    exact ⟨Or.inr rfl,by rw [hx]; norm_num⟩

theorem forward_obstruction_weights {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤6) (hn:n≤6) (h4:4≤n) (hx:Strict x) (total:mass x univ=2)
    (feas:CoverFeasible A b x) (rank:CoverKernel A)
    (bad:¬∃ T:Finset (Fin n),T.card=2 ∧ CoverGood A b T) :
    (n=4∨n=6) ∧ x=(fun _=>2/(n:ℚ)) ∧ ∃ T:Finset (Fin n),T.card=3 ∧ CoverGood A b T := by
  obtain ⟨hm6,hb,ht,hcard,hmeet⟩ := forward_packing A b x hm hx total feas bad
  subst m
  have hrows (r:Fin 6) : load (forwardU A) x r=1 := by rw [load_forward A x total,ht,hb];norm_num
  have hrank := forward_kernel A rank hcard
  obtain ⟨hcases,hxval⟩ := packing_weights (forwardU A) x h4 hn hx total hcard hmeet hrows hrank
  refine ⟨hcases,hxval,?_⟩
  rcases hcases with h|h
  · subst n
    exact ⟨({0}ᶜ),by decide,good_at_penultimate A b x hx feas 0⟩
  · subst n
    have hc (r:Fin 6) : (A r).card=3 := by
      have hh := ht r
      rw [hxval,hb] at hh
      simp [mass] at hh
      have he : ((A r).card:ℚ)=3 := by linarith
      exact_mod_cast he
    let forbidden := univ.image (fun r:Fin 6=>(A r)ᶜ)
    have hfc : forbidden.card≤6 := card_image_le.trans (by simp)
    have hnot : ¬allTrip⊆forbidden := by
      intro hh
      have h := card_le_card hh
      rw [allTrip_card] at h
      omega
    obtain ⟨T,htT,hnT⟩ := not_subset.mp hnot
    have ht3 := (mem_filter.mp htT).2
    refine ⟨T,ht3,?_⟩
    intro r
    rw [hb]
    have hh := low_good T (A r) ht3 (hc r) (fun he=>hnT (mem_image.mpr ⟨r,mem_univ _,he.symm⟩))
    exact_mod_cast hh

theorem backward_obstruction_weights {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤6) (hn:n≤6) (h4:4≤n) (hx:Strict x) (total:mass x univ=(n:ℚ)-2)
    (feas:CoverFeasible A b x) (rank:CoverKernel A)
    (bad:¬∃ T:Finset (Fin n),T.card=n-2 ∧ CoverGood A b T) :
    (n=4∨n=6) ∧ x=(fun _=>1-2/(n:ℚ)) ∧ ∃ T:Finset (Fin n),T.card=n-1 ∧ CoverGood A b T := by
  obtain ⟨hm6,hb,ht,hcard,hmeet⟩ := backward_packing A b x hm hx (by omega) total feas bad
  subst m
  let z:Fin n→ℚ:=fun i=>1-x i
  have hz : Strict z := fun i=>by dsimp [z]; constructor <;> linarith [(hx i).1,(hx i).2]
  have htotal : mass z univ=2 := by unfold mass z; rw [sum_sub_distrib]; simp [mass] at total ⊢; linarith
  have hrows (r:Fin 6) : load (backwardU A) z r=1 := by
    change load (backwardU A) (fun i=>1-x i) r=1
    rw [load_backward,ht]
    have hh : (b r:ℚ)=((A r).card:ℚ)-1 := by exact_mod_cast hb r
    linarith
  obtain ⟨hcases,hzval⟩ := packing_weights (backwardU A) z h4 hn hz htotal hcard hmeet hrows (backward_kernel A rank)
  have hxval : x=(fun _=>1-2/(n:ℚ)) := by
    funext i
    have hh := congrFun hzval i
    change 1-x i=2/(n:ℚ) at hh
    linarith
  let i:Fin n:=⟨0,by omega⟩
  exact ⟨hcases,hxval,⟨{i}ᶜ,by simp [card_compl],good_at_penultimate A b x hx feas i⟩⟩
end PubLean05
