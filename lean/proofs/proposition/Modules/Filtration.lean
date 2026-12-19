import SubstFinite

open PowerSeries
namespace HannaPowers
noncomputable section

def tailZero (k d : ℕ) (P : ESeries) : Prop := ∀ n>d, (2:ℤ)^k ∣ eCoeff n P

lemma tailZero_mono {k d e : ℕ} {P : ESeries} (h : tailZero k d P) (he : d≤e) :
    tailZero k e P := fun n hn => h n (by omega)

lemma tailZero_add {k d : ℕ} {P Q : ESeries} (hP : tailZero k d P) (hQ : tailZero k d Q) :
    tailZero k d (P+Q) := by
  intro n hn
  rw [map_add]
  exact dvd_add (hP n hn) (hQ n hn)

lemma tailZero_zero (k d : ℕ) : tailZero k d 0 := by intro n hn; simp

lemma tailZero_sum {ι : Type*} (s : Finset ι) (f : ι → ESeries) (k d : ℕ)
    (hf : ∀ i∈s, tailZero k d (f i)) : tailZero k d (∑ i ∈ s, f i) := by
  intro n hn
  rw [map_sum]
  exact Finset.dvd_sum (fun i hi => hf i hi n hn)

lemma tailZero_congr {k d : ℕ} {P Q : ESeries} (h : congruent ((2:ℤ)^k) P Q)
    (hQ : tailZero k d Q) : tailZero k d P := by
  intro n hn
  have hm := (congruent_coeff _ _ _).mp h n
  have hz := dvd_add hm (hQ n hn)
  simpa using hz

lemma tailZero_cost (k c d : ℕ) (P : ESeries) (h : c≥k ∨ bound P d) :
    tailZero k d ((((2:ℤ)^c:ℤ):ESeries)*P) := by
  intro n hn
  rw [eCoeff_int_mul]
  rcases h with hc|hb
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
  · rw [hb n hn,mul_zero]
    exact dvd_zero _

def weighted (slope slack : ℕ) (k : ℕ) (P : ESeries) : Prop :=
  ∃ q : ℕ → ESeries, P = ∑ c ∈ Finset.range k, (((2:ℤ)^c:ℤ):ESeries)*q c ∧
    ∀ c<k, bound (q c) (slope*c+slack)

lemma weighted_tailZero {slope slack k : ℕ} {P : ESeries} (h : weighted slope slack k P) :
    tailZero k (slope*(k-1)+slack) P := by
  obtain ⟨q,rfl,hq⟩ := h
  apply tailZero_sum
  intro i hi
  apply tailZero_cost
  right
  apply bound_mono (hq i (Finset.mem_range.mp hi))
  have hm : i ≤ k-1 := by have h:=Finset.mem_range.mp hi; omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _

end
end HannaPowers
