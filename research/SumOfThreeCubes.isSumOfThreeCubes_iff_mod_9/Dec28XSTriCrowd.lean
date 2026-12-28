import Dec28XSTriThreshold

/-! At the critical start J=r two centered coordinates determine the
residue of every admissible active row in the class -6 modulo 27.
Their possible classes occupy at most one third of that progression. -/
namespace ThreeCubesResearch.XS.Tri.Six

variable {r : ℕ} {n : ℤ}

def Encoded (n : ℤ) (r : ℕ) : Prop :=
  ∃ a c : ℤ, 2*|a|<3^r ∧ 2*|c|<3^r ∧ 3∣a-1 ∧ 9∣2*a+c ∧
    (3:ℤ)^(2*r+1)∣2*a^3+c^3-n

theorem Paired.encode (h : Paired n r r) (hn : 27∣n+6) (hr : 2≤r) : Encoded n r := by
  obtain ⟨a,b,c,ha,hb,hc,d,t,e⟩ := h
  have ab := sub_eq_zero.mp (Exchange.divisibility d ((abs_sub _ _).trans_lt (by omega)))
  subst b
  rw [max_self] at e
  have p := precision le_rfl d e
  obtain ⟨g,_,_,s,_⟩ := shape hn (x:=a) (y:=a) (z:=c)
    ((pow_dvd_pow (3:ℤ) (by omega : 3≤r+r+1)).trans p)
  rw [show r+r+1=2*r+1 by omega,←two_mul] at p
  exact ⟨a,c,ha,hc,g,by omega,p⟩

def first {a : ℤ} (h : 2*|a|<3^(r+2)) : Fin (3^(r+1)) := by
  refine ⟨((2*a+3^(r+2))/6).toNat,?_⟩
  have p : (0:ℤ)<3^(r+1) := by positivity
  have e : (((3:ℕ)^(r+1)):ℤ)=(3:ℤ)^(r+1) := by norm_cast
  rw [pow_succ _ (r+1)] at h ⊢
  have := abs_le.mp (le_rfl : |a|≤|a|)
  omega

def second {c : ℤ} (h : 2*|c|<3^(r+2)) : Fin (3^r) := by
  refine ⟨((2*c+3^(r+2))/18).toNat,?_⟩
  have p : (0:ℤ)<3^r := by positivity
  have e : (((3:ℕ)^r):ℤ)=(3:ℤ)^r := by norm_cast
  rw [pow_add _ r 2] at h ⊢
  norm_num at h ⊢
  have := abs_le.mp (le_rfl : |c|≤|c|)
  omega

theorem same_first {a b : ℤ} (ha : 2*|a|<3^(r+2)) (hb : 2*|b|<3^(r+2))
    (m : 3∣a-b) (e : first ha=first hb) : a=b := by
  have p := congrArg Fin.val e
  change ((2*a+3^(r+2))/6).toNat=((2*b+3^(r+2))/6).toNat at p
  obtain ⟨d,g⟩ := m
  have := abs_le.mp (le_rfl : |a|≤|a|)
  have := abs_le.mp (le_rfl : |b|≤|b|)
  omega

theorem same_second {a b : ℤ} (ha : 2*|a|<3^(r+2)) (hb : 2*|b|<3^(r+2))
    (m : 9∣a-b) (e : second ha=second hb) : a=b := by
  have p := congrArg Fin.val e
  change ((2*a+3^(r+2))/18).toNat=((2*b+3^(r+2))/18).toNat at p
  obtain ⟨d,g⟩ := m
  have := abs_le.mp (le_rfl : |a|≤|a|)
  have := abs_le.mp (le_rfl : |b|≤|b|)
  omega

#print axioms Paired.encode
#print axioms same_first
#print axioms same_second
end ThreeCubesResearch.XS.Tri.Six
