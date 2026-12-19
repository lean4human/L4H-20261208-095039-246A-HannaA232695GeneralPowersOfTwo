import BaseUnique

open PowerSeries
namespace HannaPowers
noncomputable section

def costTerm (p : ℕ × ESeries) : ESeries := (((2:ℤ)^p.1:ℤ):ESeries)*p.2

def costList (L : List (ℕ × ESeries)) : ESeries := (L.map costTerm).sum

lemma costTerm_mul (p q : ℕ × ESeries) :
    costTerm p*costTerm q=costTerm (p.1+q.1,p.2*q.2) := by
  simp only [costTerm,pow_add,Int.cast_mul]
  ring

lemma costTerm_tail (p : ℕ × ESeries) (k d : ℕ)
    (h : p.1≥k ∨ bound p.2 d) : tailZero k d (costTerm p) :=
  tailZero_cost _ _ _ _ h

lemma costList_tail (L : List (ℕ × ESeries)) (k d : ℕ)
    (h : ∀ p∈L, p.1≥k ∨ bound p.2 d) :
    tailZero k d (costList L) := by
  induction L with
  | nil => exact tailZero_zero _ _
  | cons p L ih =>
    change tailZero k d (costTerm p+costList L)
    apply tailZero_add (costTerm_tail p k d (h p (by simp)))
    apply ih
    intro q hq
    exact h q (by simp [hq])

lemma costList_append (L M : List (ℕ × ESeries)) :
    costList (L++M)=costList L+costList M := by simp [costList]

def costProduct (L M : List (ℕ × ESeries)) : List (ℕ × ESeries) :=
  L.flatMap fun p => M.map fun q => (p.1+q.1,p.2*q.2)

lemma costProduct_spec (L M : List (ℕ × ESeries)) :
    costList (costProduct L M)=costList L*costList M := by
  induction L with
  | nil => simp [costProduct,costList]
  | cons p L ih =>
    rw [costProduct,List.flatMap_cons,costList_append]
    change costList (M.map fun q => (p.1+q.1,p.2*q.2))+costList (costProduct L M)=
      (costTerm p+costList L)*costList M
    rw [ih,add_mul]
    congr 1
    clear ih
    induction M with
    | nil => simp [costList]
    | cons q M iq =>
      change costTerm (p.1+q.1,p.2*q.2)+costList (M.map fun q => (p.1+q.1,p.2*q.2))=
        costTerm p*(costTerm q+costList M)
      rw [← costTerm_mul,iq,mul_add]

def wGood (p : ℕ × ESeries) : Prop :=
  1≤p.1 ∧ bound p.2 (8*p.1-4) ∧ (2≤p.1 → bound p.2 (8*p.1-6))

lemma wGood_mul {p q : ℕ × ESeries} (hp : wGood p) (hq : wGood q) :
    wGood (p.1+q.1,p.2*q.2) := by
  refine ⟨by have := hp.1; have := hq.1; omega,?_,?_⟩
  · apply bound_mono (bound_mul hp.2.1 hq.2.1)
    have := hp.1
    have := hq.1
    omega
  · intro _
    apply bound_mono (bound_mul hp.2.1 hq.2.1)
    have := hp.1
    have := hq.1
    omega

def costPower (L : List (ℕ × ESeries)) (r : ℕ) : List (ℕ × ESeries) :=
  match r with
  | 0 => [(0,1)]
  | r+1 => costProduct L (costPower L r)

lemma costPower_spec (L : List (ℕ × ESeries)) (r : ℕ) :
    costList (costPower L r)=(costList L)^r := by
  induction r with
  | zero => simp [costPower,costList,costTerm]
  | succ r ih =>
    rw [costPower,costProduct_spec,ih,pow_succ,mul_comm]

lemma costPower_good (L : List (ℕ × ESeries)) (h : ∀ p∈L,wGood p) (r : ℕ) (hr : 1≤r) :
    ∀ p ∈ costPower L r,wGood p := by
  induction r with
  | zero => omega
  | succ r ih =>
    intro p hp
    simp only [costPower,costProduct,List.mem_flatMap,List.mem_map] at hp
    obtain ⟨a,ha,b,hb,rfl⟩ := hp
    by_cases hz : r=0
    · subst r
      simp [costPower] at hb
      subst b
      simpa using h a ha
    · exact wGood_mul (h a ha) (ih (by omega) b hb)

end
end HannaPowers
