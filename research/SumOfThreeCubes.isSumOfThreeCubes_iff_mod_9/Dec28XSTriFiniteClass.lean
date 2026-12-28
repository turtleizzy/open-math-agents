import Dec28XSTriRegular

/-! A criterion in ordinary integers for fixed-surplus rows in the
residue class -6 modulo 27. -/
namespace ThreeCubesResearch.XS.Tri.Six

variable {J r M : ℕ} {n : ℤ}

theorem precision {a b c : ℤ} {v : ℤ_[3]} (hm : r≤M)
    (pair : (3:ℤ)^r∣a-b) (e : (n:ℤ_[3])=(a+3^M*v)^3+(b-3^M*v)^3+c^3) :
    (3:ℤ)^(M+r+1)∣a^3+b^3+c^3-n := by
  have t := difference (u:=0) (j:=M) hm pair (by simp) e
  simpa [Nat.add_assoc] using t

theorem coefficient {a c : ℤ} {v : ℤ_[3]} (nz : v≠0)
    (e : (n:ℤ_[3])=(a+3^M*v)^3+(a-3^M*v)^3+c^3) :
    ∃ b : ℤ, ∃ d≥M, n=2*a^3+c^3+3^(2*d+1)*b ∧ 3∣b-2*a := by
  let u := PadicInt.unitCoeff nz
  let d := M+v.valuation
  have f : (n:ℤ_[3])-(2*(a:ℤ_[3])^3+c^3)=3^(2*d+1)*(2*a*(u:ℤ_[3])^2) := by
    rw [e,PadicInt.unitCoeff_spec nz,pow_succ _ (2*d),Nat.mul_comm 2 d,pow_mul]
    unfold d u
    rw [pow_add]
    push_cast
    ring
  have h : (3:ℤ)^(2*d+1)∣n-(2*a^3+c^3) :=
    cast_dvd.mp (by push_cast; exact ⟨_,f⟩)
  obtain ⟨b,hb⟩ := h
  have w := congrArg (fun x : ℤ => (x:ℤ_[3])) hb
  push_cast at w
  have y := mul_left_cancel₀ (pow_ne_zero (2*d+1) (by norm_num : (3:ℤ_[3])≠0)) (w.symm.trans f)
  have hu : PadicInt.toZMod (u:ℤ_[3])≠0 := (u.isUnit.map PadicInt.toZMod).ne_zero
  have sq : PadicInt.toZMod (u:ℤ_[3])^2=1 :=
    (by decide : ∀ x : ZMod 3, x≠0 → x^2=1) _ hu
  have q := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) y
  rw [map_mul,map_pow,sq,mul_one,map_mul,map_ofNat,map_intCast,map_intCast] at q
  refine ⟨b,d,Nat.le_add_right _ _,by omega,?_⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact sub_eq_zero.mpr q)

theorem Paired.classify (hn : 27∣n+6) (hJ : 2≤J) (p : Paired n J r) :
    Small n J ∨ Regular n J r ∨ Critical n J r := by
  obtain ⟨a,b,c,ha,hb,hc,d,t,e⟩ := p
  obtain ⟨p,q,_,_,_⟩ := shape hn (x:=a) (y:=b) (z:=c)
    ((pow_dvd_pow (3:ℤ) (by omega : 3 ≤ max J r+r+1)).trans
      (precision (le_max_right J r) d e))
  by_cases eq : a=b
  · subst b
    by_cases z : t=0
    · rw [z,mul_zero,add_zero,sub_zero] at e
      exact Or.inl ⟨a,a,c,ha,ha,hc,by exact_mod_cast e.symm⟩
    obtain ⟨v,k,l,g,w⟩ := coefficient z e
    exact Or.inr (Or.inr ⟨a,c,v,k,ha,hc,by omega,l,g,w⟩)
  obtain ⟨k,u,g,unit⟩ := order_three (sub_ne_zero.mpr eq)
  have rk : r≤k := by
    by_contra! f
    have h := (pow_dvd_pow (3:ℤ) (show k+1≤r from f)).trans d
    rw [g,pow_succ] at h
    exact unit ((mul_dvd_mul_iff_left (by positivity : (3:ℤ)^k≠0)).mp h)
  have kj : k<J := by
    by_contra! f
    have h := (pow_dvd_pow (3:ℤ) f).trans (show (3:ℤ)^k∣a-b from ⟨u,g⟩)
    exact eq (sub_eq_zero.mp (Exchange.divisibility h ((abs_sub _ _).trans_lt (by omega))))
  rw [max_eq_left (rk.trans kj.le)] at e
  exact Or.inr (Or.inl ⟨a,b,c,u,k,ha,hb,hc,by omega,unit,rk,kj,g,
    by simpa only [neg_sub] using dvd_neg.mpr (precision kj.le ⟨u,g⟩ e)⟩)

theorem finite_class (hn : 27∣n+6) (hJ : 2≤J) (hr : 2≤r) :
    Strong n J (r+1) ↔ Small n J ∨ Regular n J r ∨ Critical n J r := by
  rw [paired_iff hn hJ hr]
  constructor
  · exact fun h => h.elim Or.inl (Paired.classify hn hJ)
  · rintro (h|h|h)
    · exact Or.inl h
    · exact Or.inr h.paired
    · exact Or.inr h.paired

#print axioms coefficient
#print axioms finite_class
end ThreeCubesResearch.XS.Tri.Six
