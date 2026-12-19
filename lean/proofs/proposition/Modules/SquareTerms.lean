import WeightedTerms

open PowerSeries
namespace HannaPowers
noncomputable section

lemma bounded_half {P : ESeries} {d : ℕ} (h : (2:ESeries) ∣ P) (hd : bound P d) :
    ∃ Q : ESeries, P=2*Q ∧ bound Q d := by
  obtain ⟨Q,rfl⟩ := h
  refine ⟨Q,rfl,?_⟩
  intro n hn
  have he := hd n hn
  change eCoeff n (((2:ℤ):ESeries)*Q)=0 at he
  rw [eCoeff_int_mul] at he
  omega

lemma square_zero_half {P : ESeries} {d : ℕ} (hP : eCoeff 0 P=0) (hd : bound P d) :
    ∃ Q : ESeries, P^2=2*Q ∧ bound Q (d+d) := by
  apply bounded_half _ (by rw [pow_two]; exact bound_mul hd hd)
  change (((2:ℤ):ESeries) ∣ P^2)
  rw [int_dvd_iff]
  intro n
  cases n with
  | zero => rw [pow_two,eCoeff_mul]; simp [hP]
  | succ n => exact square_even_coeff P (by omega)

lemma square_base_half :
    ∃ Q : ESeries, V0^2-1=2*Q ∧ bound Q 4 := by
  apply bounded_half (square_congruent V0 (by rw [V0_coeff]; decide))
  intro n hn
  rw [map_sub,pow_two,bound_mul V0_bound V0_bound n (by omega),eCoeff_one,ite_eq_right (by omega : n≠0)]
  norm_num

lemma costList_range (k : ℕ) (V : ℕ → ESeries) :
    costList ((List.range k).map fun c => (c,V c)) =
      ∑ c ∈ Finset.range k, costTerm (c,V c) := by
  induction k with
  | zero => simp [costList]
  | succ k ih =>
    rw [List.range_succ,List.map_append,costList_append,Finset.sum_range_succ,ih]
    simp [costList]

lemma squareTerms (V : ℕ → ESeries) (h0 : V 0=V0)
    (hV : ∀ c>0, bound (V c) (8*c)) (hZ : ∀ c>0, eCoeff 0 (V c)=0) (k : ℕ) (hk : k>0) :
    ∃ L : List (ℕ × ESeries), (∑ c ∈ Finset.range k, costTerm (c,V c))^2-1=costList L ∧
      ∀ p∈L,wGood p := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨Q,hQ,hD⟩ := square_base_half
      refine ⟨[(1,Q)],?_,?_⟩
      · simpa [costList,costTerm,h0] using hQ
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst p
        exact ⟨by omega,hD,by omega⟩
    | succ k =>
      let c := k+1
      obtain ⟨L,hL,hgood⟩ := ih (by omega)
      obtain ⟨Q,hQ,hD⟩ := square_zero_half (hZ c (by omega)) (hV c (by omega))
      let U := (List.range c).map fun e => (e+c+1,V e*V c)
      refine ⟨L++U++[(2*c+1,Q)],?_,?_⟩
      · change (∑ i ∈ Finset.range (c+1), costTerm (i,V i))^2-1=_
        rw [Finset.sum_range_succ,costList_append,costList_append,← hL]
        have hU : costList U=(∑ e ∈ Finset.range c,costTerm (e,V e))*2*costTerm (c,V c) := by
          rw [Finset.sum_mul,Finset.sum_mul]
          have he : U = costProduct ((List.range c).map fun e => (e,V e)) [(c+1,V c)] := by
            simp [U,costProduct,Nat.add_assoc,List.flatMap_map]
            induction List.range c with
            | nil => rfl
            | cons a l ih => simp [ih]
          rw [he,costProduct_spec,costList_range]
          simp only [costList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
          rw [← Finset.sum_mul,← Finset.sum_mul]
          simp only [costTerm,pow_succ,Int.cast_mul,Int.cast_ofNat]
          ring
        rw [hU]
        simp only [costList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        have hsq : costTerm (c,V c)^2=costTerm (2*c+1,Q) := by
          simp only [costTerm,mul_pow,hQ,pow_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
          ring
        rw [← hsq]
        ring
      · intro p hp
        simp only [List.mem_append,List.mem_singleton] at hp
        rcases hp with ((hl|hu)|hq)
        · exact hgood p hl
        · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
          have hec := List.mem_range.mp he
          have hb := hV c (by omega)
          by_cases hz : e=0
          · subst e
            rw [h0]
            refine ⟨by omega,?_,?_⟩
            · exact bound_mono (bound_mul V0_bound hb) (by omega)
            · intro _
              exact bound_mono (bound_mul V0_bound hb) (by omega)
          · have hbe := hV e (by omega)
            refine ⟨by omega,?_,?_⟩
            · exact bound_mono (bound_mul hbe hb) (by omega)
            · intro _
              exact bound_mono (bound_mul hbe hb) (by omega)
        · subst p
          exact ⟨by omega,bound_mono hD (by omega),fun _ => bound_mono hD (by omega)⟩

end
end HannaPowers
