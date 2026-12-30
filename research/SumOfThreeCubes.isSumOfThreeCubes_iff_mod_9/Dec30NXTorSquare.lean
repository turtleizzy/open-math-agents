import Dec30NXTorChord

/-! Fermat's theorem in exponent three rules out square discriminants of nondegenerate rational conics. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

theorem split_false {a b c d : ℤ} (h : a+b=c) (hc : IsCoprime a c)
    (p : a*b*c=d^3) (hd : d≠0) : False := by
  obtain ⟨x,y,q⟩ := hc
  have ab : IsCoprime a b := ⟨x+y,y,by linear_combination q+y*h⟩
  have bc : IsCoprime b c := ⟨-x,x+y,by linear_combination q-x*h⟩
  have pc : IsCoprime (a*b) c := (show IsCoprime a c from ⟨x,y,q⟩).mul_left bc
  obtain ⟨⟨g,hg⟩,z,hz⟩ := Int.eq_pow_of_mul_eq_pow_odd pc (by decide) p
  obtain ⟨⟨u,hu⟩,v,hv⟩ := Int.eq_pow_of_mul_eq_pow_odd ab (by decide) hg
  have ne : a*b*c≠0 := by rw [p];exact pow_ne_zero _ hd
  rw [hu,hv,hz] at ne h
  simp only [ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : (3:ℕ)≠0),not_or] at ne
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) u v z ne.1.1 ne.1.2 ne.2 h

theorem nonsquare_rat {t y : ℚ} (ht : t≠0) : y^2≠1-4*t^3 := by
  intro e
  let q := (1-y)/2
  have eq : q*(1-q)=t^3 := by
    unfold q
    linear_combination -e/4
  let a := q.num
  let b := (q.den:ℤ)
  have cp : IsCoprime a b := by
    rw [Int.isCoprime_iff_nat_coprime]
    unfold b a
    rw [Int.natAbs_natCast]
    exact q.reduced
  have hn : b≠0 := by unfold b; exact_mod_cast q.den_ne_zero
  have iq : (a:ℚ)/b=q := by unfold a b;simpa using q.num_div_den
  have qp : ((a*(b-a)*b:ℤ):ℚ)=(t*b)^3 := by
    have bn : (b:ℚ)≠0 := by exact_mod_cast hn
    rw [←iq] at eq
    field_simp at eq
    push_cast
    linear_combination (b:ℚ)*eq
  have p : a*(b-a)*b=(t*b).num^3 := by
    simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num qp
  have ne : (t*b).num≠0 := by
    intro z
    have h0 : a*(b-a)*b=0 := by rw [p,z];simp
    have e0 : (t*(b:ℚ))^3=0 := by rw [←qp,h0];simp
    exact pow_ne_zero 3 (mul_ne_zero ht (by exact_mod_cast hn)) e0
  exact split_false (a:=a) (b:=b-a) (c:=b) (by ring) cp p ne

def discr (u v : ℤ) := v*(v^3-4*u^3)

theorem nonsquare {u v : ℤ} (hu : u≠0) (hv : v≠0) : ¬IsSquare (discr u v) := by
  rintro ⟨y,hy⟩
  have t : (u:ℚ)/v≠0 := div_ne_zero (show (u:ℚ)≠0 by exact_mod_cast hu)
    (show (v:ℚ)≠0 by exact_mod_cast hv)
  apply nonsquare_rat (y:=(y:ℚ)/(v:ℚ)^2) t
  have h : (v:ℚ)*((v:ℚ)^3-4*(u:ℚ)^3)=(y:ℚ)*y := by unfold discr at hy;exact_mod_cast hy
  field_simp
  linear_combination -h

#print axioms split_false
#print axioms nonsquare_rat
#print axioms nonsquare
end Toric

end ThreeCubesResearch.NX
