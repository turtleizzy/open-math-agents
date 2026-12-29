import Dec26MAClusterStep

/-! Preserve the two residue prescriptions while growing the data.
Only every second term is used to construct the incidence. -/
namespace ThreeCubesResearch.Cluster

structure Seed (n m a b w : ℤ) : Prop where
  pos : 1≤a
  le : a≤b
  high : 9≤ m*b
  big : 9∣m*b
  first : 9∣a-1
  aux : 9∣w
  unit : 3∣n → (9∣b-1 ∨ 9∣b+1)
  zero : ¬3∣n → 9∣b
  residue : a∣m^2*1*b^6-1
  last : a^6-1=m*b*w

structure Data (n m P V b : ℤ) : Prop where
  pos : 2≤P
  le : 2*P≤V
  first : 9∣P+1
  tall : 9∣V
  unit : 3∣n → (9∣b-1 ∨ 9∣b+1)
  zero : ¬3∣n → 9∣b
  residue : P∣m^4*V^6-1
  last : P^6-1=m*b*V

variable {n m a b w : ℤ}

theorem start (hm : m=n^2) (hn : n≠0) : ∃ b : ℤ, Seed n m 1 b 0 := by
  have hp : 1≤ m := hm.symm ▸ Int.add_one_le_of_lt (sq_pos_of_ne_zero hn)
  by_cases h3 : 3∣n
  · have h9 : 9∣m := by rw [hm];exact pow_dvd_pow_of_dvd h3 2
    exact ⟨1,by constructor <;> simp [h3] <;> omega⟩
  · exact ⟨9,by constructor <;> simp [h3];omega⟩

theorem advance (hm : 1≤ m) (h : Seed n m a b w) :
    ∃ P V a' b' : ℤ, b<P ∧ b<b' ∧ Data n m P V b ∧ Seed n m a' b' V := by
  obtain ⟨P,hP⟩ := h.residue
  obtain ⟨V,hV,hVw⟩ := update h.big hP h.last
  have h9V : 9∣V := by have := h.aux;omega
  have h9 : 9∣m*V := dvd_mul_of_dvd_right h9V _
  have h9P : 9∣P+1 := by
    have hx := (lift_pow h.big hP).2
    have hy := dvd_mul_of_dvd_left h.first P
    rw [sub_mul,one_mul] at hy
    omega
  have ht := rotate (show 1*m^2=m^2 by ring) hP hV
  have hu : P∣m^4*V^6-1 := by rw [←show m^2*m^2=m^4 by ring];exact ht
  obtain ⟨h1,h2⟩ := grow hm le_rfl h.pos h.le h.high hP hV
  have hb : 1≤b := h.pos.trans h.le
  have hbp : b<P := by nlinarith
  have hv : 9≤ m*V := by have := h.high;nlinarith
  have hd : Data n m P V b := ⟨by omega,h2,h9P,h9V,h.unit,h.zero,hu,hV⟩
  obtain ⟨a',ha'⟩ := ht
  have hw : P^6-1=m*V*b := by rw [hV];ring
  obtain ⟨b',hb',hbb⟩ := update h9 ha' hw
  have hf : 9∣a'-1 := by
    have hx := (lift_pow h9 ha').2
    have hy := dvd_mul_of_dvd_left h9P a'
    rw [add_mul,one_mul] at hy
    omega
  have hr := rotate (show m^2*1=m^2 by ring) ha' hb'
  obtain ⟨h3,h4⟩ := grow hm (one_le_pow₀ hm) (by omega) (by omega) hv ha' hb'
  have ha : V<a' := by nlinarith
  refine ⟨P,V,a',b',hbp,by omega,hd,by omega,by omega,?_,?_,hf,h9V,?_,?_,hr,?_⟩
  · nlinarith
  · have hx := dvd_mul_of_dvd_left hbb m
    rw [add_mul,mul_comm b m,mul_comm b' m] at hx
    have := h.big
    omega
  · intro h3
    have := h.unit h3
    omega
  · intro h3
    have := h.zero h3
    omega
  · rw [hb'];ring

theorem unbounded (hm : m=n^2) (hn : n≠0) (k : ℕ) :
    ∃ P V b : ℤ, k<P ∧ Data n m P V b := by
  have hp : 1≤ m := hm.symm ▸ Int.add_one_le_of_lt (sq_pos_of_ne_zero hn)
  have ex : ∃ a b w : ℤ, k≤b ∧ Seed n m a b w := by
    induction k with
    | zero =>
      obtain ⟨b,hb⟩ := start hm hn
      exact ⟨1,b,0,by have := hb.le;omega,hb⟩
    | succ k ih =>
      obtain ⟨a,b,w,hk,h⟩ := ih
      obtain ⟨_,V,a',b',_,hl,_,hs⟩ := advance hp h
      exact ⟨a',b',V,by omega,hs⟩
  obtain ⟨a,b,w,hk,h⟩ := ex
  obtain ⟨P,V,_,_,hl,_,hd,_⟩ := advance hp h
  exact ⟨P,V,b,hk.trans_lt hl,hd⟩

#print axioms start
#print axioms advance
#print axioms unbounded
end ThreeCubesResearch.Cluster
