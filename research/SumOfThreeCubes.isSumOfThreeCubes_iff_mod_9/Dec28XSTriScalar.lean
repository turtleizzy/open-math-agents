import Dec28XSTriApprox

/-! One scaled ternary entry and two fixed ordinary integers. -/
namespace ThreeCubesResearch.XS.Tri

def Strong (n : ℤ) (J R : ℕ) : Prop :=
  ∃ x y z : Ternary, ∀ j≥J, (3:ℤ)^(j+R) ∣ x.val j^3+y.val j^3+z.val j^3-n

theorem Strong.weaken {n : ℤ} {J R K S : ℕ} (h : Strong n J R) (start : J≤K)
    (surplus : S≤R) : Strong n K S := by
  obtain ⟨x,y,z,g⟩ := h
  exact ⟨x,y,z,fun j hj => (pow_dvd_pow _ (Nat.add_le_add_left surplus j)).trans
    (g j (start.trans hj))⟩

theorem unchanged {a : ℤ} {j J : ℕ} (ha : 2*|a|<3^J) (hj : J≤j) :
    (digits a).val j=a :=
  (digits a).is_int (ha.trans_le (pow_le_pow_right₀ (by decide) hj)) (digits_limit _)

theorem scaled_tail {n a b v : ℤ} {J k : ℕ} (ha : 2*|a|<3^J) (hb : 2*|b|<3^J)
    (hk : k<J) (root : 9∣v-1) (eq : n=a^3+b^3+3^(3*k)*v) :
    Strong n J (2*k+1) := by
  obtain ⟨u,hu⟩ := unit_three (Or.inl rfl) root
  let z := (3:ℤ_[3])^k*u
  have ez : z^3=3^(3*k)*(v:ℤ_[3]) := by
    unfold z
    rw [mul_pow,←pow_mul,Nat.mul_comm,hu]
  refine ⟨digits a,digits b,digits z,?_⟩
  intro j hj
  rw [unchanged ha hj,unchanged hb hj,eq,
    show a^3+b^3+(digits z).val j^3-(a^3+b^3+3^(3*k)*v)=
      (digits z).val j^3-3^(3*k)*v by ring]
  apply cast_dvd.mp
  push_cast
  rw [←ez]
  exact cube_error (hk.trans_le hj)
    (by simpa only [neg_sub] using dvd_neg.mpr (digits_error z j)) (dvd_mul_right _ _)

theorem unit_tail {n b c : ℤ} (hb : |b|≤1) (hc : c=1 ∨ c= -1) (root : 9∣n-b^3-c)
    {k : ℕ} (hk : 0<k) : Strong n (3*k+1) (2*k+1) := by
  obtain ⟨a,v,ha,e,r⟩ := prescribed 1 hc root (k:=3*k) (by omega)
  have p := pow_le_pow_right₀ (by decide : (1:ℤ)≤3) (by omega : 1≤3*k+1)
  refine scaled_tail ha (b:=b) (by norm_num at p; omega) (by omega) r ?_
  linear_combination e

theorem double_unit {n c : ℤ} (hc : c=1 ∨ c= -1) (root : 9∣n-c)
    {k : ℕ} (hk : 0<k) : Strong n (9*k+1) (10*k+1) := by
  obtain ⟨a,w,ha,e,r⟩ := prescribed 1 hc root (k:=9*k) (by omega)
  obtain ⟨b,v,hb,f,s⟩ := prescribed 1 (Or.inl rfl) r (k:=6*k) (by omega)
  let B := (3:ℤ)^(3*k)*b
  have hB : 2*|B|<3^(9*k+1) := by
    unfold B
    rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<3^(3*k)),
      mul_left_comm,show 9*k+1=3*k+(6*k+1) by omega,pow_add]
    exact mul_lt_mul_of_pos_left hb (by positivity)
  have val : n=a^3+B^3+3^(3*(5*k))*v := by
    unfold B
    rw [e,f,mul_pow,←pow_mul,show 3*k*3=9*k by omega,
      show 3*(5*k)=9*k+6*k by omega,pow_add]
    ring
  have g := scaled_tail ha hB (k:=5*k) (by omega) s val
  rwa [show 2*(5*k)+1=10*k+1 by omega] at g

#print axioms unit_tail
#print axioms double_unit
end ThreeCubesResearch.XS.Tri
