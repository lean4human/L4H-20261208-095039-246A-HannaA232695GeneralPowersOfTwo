import Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Intervals

open PowerSeries
namespace HannaPowers
noncomputable section

def congruent (m : ℤ) (A B : ESeries) : Prop := (m:ESeries) ∣ A-B

lemma congruent_coeff (m : ℤ) (A B : ESeries) :
    congruent m A B ↔ ∀ n, m ∣ eCoeff n A-eCoeff n B := by
  rw [congruent,int_dvd_iff]
  simp only [map_sub]

lemma congruent_refl (m : ℤ) (A : ESeries) : congruent m A A := by
  simp [congruent]

lemma congruent_symm {m : ℤ} {A B : ESeries} (h : congruent m A B) : congruent m B A := by
  unfold congruent at *
  rw [← neg_sub]
  exact dvd_neg.mpr h

lemma congruent_trans {m : ℤ} {A B C : ESeries} (h : congruent m A B) (h' : congruent m B C) : congruent m A C := by
  unfold congruent at *
  have he : A-C=(A-B)+(B-C) := by ring
  rw [he]
  exact dvd_add h h'

lemma congruent_add {m : ℤ} {A B C D : ESeries} (h : congruent m A B) (h' : congruent m C D) :
    congruent m (A+C) (B+D) := by
  unfold congruent at *
  have he : A+C-(B+D)=(A-B)+(C-D) := by ring
  rw [he]
  exact dvd_add h h'

lemma congruent_mul {m : ℤ} {A B C D : ESeries} (h : congruent m A B) (h' : congruent m C D) :
    congruent m (A*C) (B*D) := by
  unfold congruent at *
  have he : A*C-B*D=(A-B)*C+B*(C-D) := by ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h' _)

lemma congruent_pow {m : ℤ} {A B : ESeries} (h : congruent m A B) (k : ℕ) :
    congruent m (A^k) (B^k) := by
  induction k with
  | zero => exact congruent_refl _ _
  | succ k ih => rw [pow_succ,pow_succ]; exact congruent_mul ih h

lemma square_even_coeff (P : ESeries) {n : ℕ} (hn : n>0) :
    (2:ℤ) ∣ eCoeff n (P^2) := by
  rw [pow_two,eCoeff_mul]
  let t : ℕ → ℤ := fun i => (n.choose i:ℤ)*eCoeff i P*eCoeff (n-i) P
  change 2 ∣ ∑ i ∈ Finset.range (n+1), t i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  apply Finset.sum_involution (g := fun i _ => n-i)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hsym : t (n-i)=t i := by
      dsimp [t]
      rw [Nat.choose_symm (by omega : i≤n),Nat.sub_sub_self (by omega : i≤n)]
      ring
    rw [hsym]
    exact (show ∀ a : ZMod 2, a+a=0 by decide) _
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    intro hfix0
    have hfix : 2*i=n := by omega
    have hip : i>0 := by omega
    have hc : 2 ∣ n.choose i := by
      rw [← hfix]
      have he : (2*i).choose i = 2*((2*i-1).choose (i-1)) := by
        obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
        rw [show 2*(j+1)=2*j+1+1 by omega,Nat.choose_succ_succ]
        rw [← Nat.choose_symm (show j+1≤2*j+1 by omega)]
        rw [show 2*j+1-(j+1)=j by omega]
        simp only [Nat.add_sub_cancel]
        omega
      rw [he]
      exact dvd_mul_right _ _
    have hz : (n.choose i:ZMod 2)=0 := by
      obtain ⟨k,hk⟩ := hc
      rw [hk,Nat.cast_mul]
      rw [show ((2:ℕ):ZMod 2)=0 by decide,zero_mul]
    apply hne
    dsimp [t]
    push_cast
    rw [hz,zero_mul,zero_mul]
  · intro i hi
    simp only [Finset.mem_range] at *
    omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    omega

lemma square_congruent (P : ESeries) (hP : eCoeff 0 P=1) :
    congruent 2 (P^2) 1 := by
  rw [congruent_coeff]
  intro n
  by_cases hn : n=0
  · subst n
    rw [eCoeff_one,ite_eq_left rfl,pow_two,eCoeff_mul]
    simp [hP]
  · rw [eCoeff_one,ite_eq_right hn,sub_zero]
    exact square_even_coeff P (by omega)

end
end HannaPowers
