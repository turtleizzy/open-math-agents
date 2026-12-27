import Dec26RemEven
import Dec26RemPrimitive
import Dec26RemOptimal

/-! All roots are accounted for, including the branch where s is even.
The normalization 3a+sb=1 loses no obtainable triple. -/
namespace ThreeCubesResearch.CuspRem

def Captured (N s x y z : ℤ) : Prop :=
  x+y=s ∧ 3*N=x^3+y^3+z^3 ∧ IsCoprime (s^3-12*N) z ∧
    (Odd s ∨ Odd x ∧ Odd y ∧ Odd z)

variable {N x y z s a b c e : ℤ}

theorem captures (h : quartic N a b c e s=0) :
    ∃ x : ℤ, Captured N s x (s-x) (P N a b c s) ∧
      Q N a b c s+e*(s^3-12*N)=3*(2*x-s) := by
  obtain ⟨x,hx,hd⟩ := outputs h
  refine ⟨x,⟨by ring,hx,root_coprime h,?_⟩,hd⟩
  by_cases hs : Odd s
  · exact Or.inl hs
  have ht := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hs)
  exact Or.inr (Parity.all_odd ht h rfl hx hd)

theorem normalized (h : Captured N s x y z) :
    ∃ a b c e : ℤ, 3*a+s*b=1 ∧ P N a b c s=z ∧
      Q N a b c s+e*(s^3-12*N)=3*(x-y) ∧ quartic N a b c e s=0 := by
  obtain ⟨hs,he,hp,ht|⟨hx,hy,hz⟩⟩ := h
  · have h2 : IsCoprime (s^3-12*N) 2 := by
      apply IsCoprime.symm
      apply Int.prime_two.coprime_iff_not_dvd.mpr
      have hu : Odd (s^3) := ht.pow
      rw [Int.odd_iff] at hu
      omega
    exact make hs he rfl (h2.mul_right hp)
  · rw [show y=s-x by omega] at he hy ⊢
    rw [show x-(s-x)=2*x-s by omega]
    exact Parity.even_make hx hy hz he hp

theorem exact_range (N s : ℤ) :
    (∃ a b c e : ℤ, quartic N a b c e s=0) ↔
      ∃ x y z : ℤ, Captured N s x y z := by
  constructor
  · rintro ⟨a,b,c,e,h⟩
    obtain ⟨x,hx,_⟩ := captures h
    exact ⟨x,_,_,hx⟩
  rintro ⟨x,y,z,h⟩
  obtain ⟨a,b,c,e,_,_,_,h₀⟩ := normalized h
  exact ⟨a,b,c,e,h₀⟩

theorem exact_range_normalized (N s : ℤ) :
    (∃ a b c e : ℤ, 3*a+s*b=1 ∧ quartic N a b c e s=0) ↔
      ∃ x y z : ℤ, Captured N s x y z := by
  constructor
  · rintro ⟨a,b,c,e,_,h⟩
    exact (exact_range N s).mp ⟨a,b,c,e,h⟩
  rintro ⟨x,y,z,h⟩
  obtain ⟨a,b,c,e,h₁,_,_,h₂⟩ := normalized h
  exact ⟨a,b,c,e,h₁,h₂⟩

theorem normalized_digit (hn : ¬3∣N) (ha : 3*a+s*b=1)
    (h : quartic N a b c e s=0) : e%3=1 := by
  obtain ⟨x,⟨_,he,_,_⟩,hq⟩ := captures h
  have h9 : ¬9∣3*N := by omega
  have hs : 3∣s+N := by
    rcases (by omega : 3*N%9=3 ∨ 3*N%9=6) with he'|he'
    · have ht := residues (x:=x) (y:=s-x) (z:=P N a b c s) (by rw [←he];exact he')
      omega
    have hw : (-x)^3+(-(s-x))^3+(-(P N a b c s))^3= -(3*N) := by rw [he];ring
    have ht := residues (x:=-x) (y:=-(s-x)) (z:=-(P N a b c s))
      (by rw [hw];change (-(3*N))%9=3%9;omega)
    omega
  have h1 := congrArg (Int.castRingHom (ZMod 3)) ha
  have h2 := congrArg (Int.castRingHom (ZMod 3)) hq
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hs
  push_cast at h3
  simp [Q,show (3:ZMod 3)=0 by decide,show (12:ZMod 3)=0 by decide,
    show (18:ZMod 3)=0 by decide,show (36:ZMod 3)=0 by decide] at h1 h2
  have hh : (e:ZMod 3)=1 := (by decide : ∀ r n b e : ZMod 3, r*b=1 →
    r*(n*b)+e*r=0 → r+n=0 → e=1) _ _ _ _ h1 h2 h3
  have ht : e ≡ 1 [ZMOD 3] := (ZMod.intCast_eq_intCast_iff e 1 3).mp (by simpa using hh)
  exact ht

#print axioms exact_range
#print axioms exact_range_normalized
#print axioms normalized_digit

end ThreeCubesResearch.CuspRem
