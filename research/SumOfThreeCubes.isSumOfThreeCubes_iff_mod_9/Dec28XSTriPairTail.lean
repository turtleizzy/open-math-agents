import Dec28XSTriExchange

/-! A finite centered pair with a valid 3-adic exchange produces
a balanced ternary row without any endpoint assumptions. -/
namespace ThreeCubesResearch.XS.Tri.Six

variable {j J r M : ℕ} {n : ℤ}

theorem offset {a : ℤ} {v : ℤ_[3]} {u : ℤ}
    (small : 2*|a|<3^J) (hj : J≤j) (hm : J≤M)
    (b : 2*|u|<3^(j-M)) (h : (3:ℤ_[3])^(j-M)∣v-u) :
    (digits (a+3^M*v)).val j=a+3^M*u := by
  by_cases f : M≤j
  · rw [← Nat.add_sub_of_le f] at b h ⊢
    rw [Nat.add_sub_cancel_left] at b h
    exact shifted (r:=M) (d:=j-M) (small.trans_le ((pow_le_pow_right₀ (by decide) hm).trans
      (le_mul_of_one_le_right (by positivity) (by omega)))) h
  · rw [Nat.sub_eq_zero_of_le (by omega : j≤M),pow_zero] at b
    rw [show u=0 by apply abs_eq_zero.mp; have := abs_nonneg u; omega,mul_zero,add_zero]
    apply (digits (a+3^M*v)).val_eq (small.trans_le (pow_le_pow_right₀ (by decide) hj))
    rw [digits_limit,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : j≤M)) _

theorem difference {a b c u : ℤ} {v : ℤ_[3]} (hm : r≤M)
    (pair : (3:ℤ)^r∣a-b) (p : (3:ℤ_[3])^(j-M)∣v-u)
    (e : (n:ℤ_[3])=(a+3^M*v)^3+(b-3^M*v)^3+c^3) :
    (3:ℤ)^(j+(r+1))∣(a+3^M*u)^3+(b+3^M*(-u))^3+c^3-n := by
  have h := cast_dvd.mpr pair
  rw [Int.cast_sub] at h
  obtain ⟨d,hd⟩ := dvd_add h (dvd_mul_of_dvd_left (pow_dvd_pow _ hm) ((u:ℤ_[3])+v))
  obtain ⟨s,hs⟩ := p
  apply cast_dvd.mp
  push_cast
  rw [e,show ((a:ℤ_[3])+3^M*(u:ℤ_[3]))^3+(b+3^M*(-(u:ℤ_[3])))^3+c^3-
      ((a+3^M*v)^3+(b-3^M*v)^3+c^3)=
      -3*3^M*((a:ℤ_[3])+b)*(v-u)*((a:ℤ_[3])-b+3^M*(u+v)) by ring,hs,hd]
  apply (pow_dvd_pow _ (by omega : j+(r+1)≤M+(j-M)+r+1)).trans
  refine ⟨-((a:ℤ_[3])+b)*s*d,?_⟩
  rw [pow_succ,pow_add,pow_add]
  ring

theorem Paired.solve (s : Paired n J r) : Strong n J (r+1) := by
  obtain ⟨a,b,c,ha,hb,hc,p,v,e⟩ := s
  let M := max J r
  have hm : J≤M := le_max_left _ _
  refine ⟨digits (a+3^M*v),digits (b+3^M*(-v)),digits c,?_⟩
  intro j hj
  let u := (digits v).val (j-M)
  have bu : 2*|u|<3^(j-M) := (digits v).centered _
  have eu : (3:ℤ_[3])^(j-M)∣v-(u:ℤ_[3]) := digits_error _ _
  have en : (3:ℤ_[3])^(j-M)∣-v-((-u:ℤ):ℤ_[3]) := by
    rw [Int.cast_neg,←neg_sub']
    exact dvd_neg.mpr eu
  rw [offset ha hj hm bu eu,offset hb hj hm (by rw [abs_neg]; exact bu) en,unchanged hc hj]
  exact difference (le_max_right _ _) p eu e

theorem Small.solve (s : Small n J) (r : ℕ) : Strong n J r := by
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := s
  refine ⟨digits a,digits b,digits c,?_⟩
  intro j hj
  rw [unchanged ha hj,unchanged hb hj,unchanged hc hj,e,sub_self]
  exact dvd_zero _

theorem paired_iff (hn : 27∣n+6) (hJ : 2≤J) (hr : 2≤r) :
    Strong n J (r+1) ↔ Small n J ∨ Paired n J r :=
  ⟨extract hn hJ hr,fun h => h.elim (fun s => s.solve _) Paired.solve⟩

#print axioms Paired.solve
#print axioms paired_iff
end ThreeCubesResearch.XS.Tri.Six
