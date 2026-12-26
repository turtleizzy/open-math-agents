import Dec26ThreePatch
import LocalSolutions

/-! Local lifting and projective stability at all other primes. -/
namespace ThreeCubesResearch.CubicPatch
open TripleReciprocity

variable {n a b u v : ℤ} {p q : ℕ}

lemma AtPrime.scale {x y t : ZMod q} [Fact q.Prime]
    (h : AtPrime n p q x y) (nt : t≠0) : AtPrime n p q (t*x) (t*y) := by
  obtain ⟨hn,h⟩ := h
  refine ⟨?_,?_⟩
  · rw [show (t*x)^2-t*x*(t*y)+(t*y)^2=t^2*(x^2-x*y+y^2) by ring]
    exact mul_ne_zero (pow_ne_zero _ nt) hn
  split_ifs at h ⊢
  · exact h.scale nt
  · rw [←mul_add,h,mul_zero]
  · rw [h,mul_zero]

lemma Patch.transport (h : Patch n p a b) {t : ℤ} (ht : IsCoprime t (9*(n.natAbs:ℤ)))
    (hu : u≡t*a [ZMOD 9*(n.natAbs:ℤ)]) (hv : v≡t*b [ZMOD 9*(n.natAbs:ℤ)]) :
    Patch n p u v := by
  have dd : (9:ℤ)∣9*(n.natAbs:ℤ) := dvd_mul_right _ _
  have nt := Int.prime_three.coprime_iff_not_dvd.mp
    (ht.symm.of_isCoprime_of_dvd_left (dvd_trans (by decide : (3:ℤ)∣9) dd))
  refine ⟨(h.1.scale nt).move (hu.of_dvd dd) (hv.of_dvd dd),?_⟩
  intro q hq ne
  have pr := Nat.prime_of_mem_primeFactors hq
  let : Fact q.Prime := ⟨pr⟩
  have dq : (q:ℤ)∣9*(n.natAbs:ℤ) := dvd_mul_of_dvd_right
    (Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hq)) _
  have notq : (t:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    ((Nat.prime_iff_prime_int.mp pr).coprime_iff_not_dvd.mp (ht.symm.of_isCoprime_of_dvd_left dq))
  rw [(ZMod.intCast_eq_intCast_iff _ _ q).mpr (hu.of_dvd dq),
    (ZMod.intCast_eq_intCast_iff _ _ q).mpr (hv.of_dvd dq),Int.cast_mul,Int.cast_mul]
  exact (h.2 q hq ne).scale notq

lemma lift_xyz (hp : q.Prime) (ne : q≠3) (j : ℕ) {x y z : ZMod q}
    (eq : x^3+y^3+z^3=n) (h : x^2-x*y+y^2≠0) :
    ∃ a b c : ℤ, (a:ZMod q)=x ∧ (b:ZMod q)=y ∧ a^3+b^3+c^3≡n [ZMOD (q:ℤ)^j] := by
  let : Fact q.Prime := ⟨hp⟩
  let c : ℤ := z.val
  have hc : (c:ZMod q)=z := by simp [c]
  by_cases hx : x=0
  · have hy : y≠0 := by intro e;apply h;simp [hx,e]
    obtain ⟨b,hb,hd⟩ := cube_smooth (n:=n-c^3) hp ne hy
      (by rw [Int.cast_sub,Int.cast_pow,hc];rw [hx] at eq;linear_combination eq) j
    refine ⟨0,b,c,by simp [hx],hb,Int.modEq_iff_dvd.mpr ?_⟩
    rw [show n-((0:ℤ)^3+b^3+c^3)= -(b^3-(n-c^3)) by ring]
    exact dvd_neg.mpr hd
  let b : ℤ := y.val
  have hb : (b:ZMod q)=y := by simp [b]
  obtain ⟨a,ha,hd⟩ := cube_smooth (n:=n-b^3-c^3) hp ne hx
    (by simp only [Int.cast_sub,Int.cast_pow,hb,hc];linear_combination eq) j
  refine ⟨a,b,c,ha,hb,Int.modEq_iff_dvd.mpr ?_⟩
  rw [show n-(a^3+b^3+c^3)= -(a^3-(n-b^3-c^3)) by ring]
  exact dvd_neg.mpr hd

lemma residue (hq : q.Prime) (ne : q≠3) (p : ℕ) (n : ℤ) :
    ∃ x y z : ZMod q, x^3+y^3+z^3=0 ∧ AtPrime n p q x y := by
  let : Fact q.Prime := ⟨hq⟩
  by_cases e : q=p
  · obtain ⟨x,y,z,he,hn,h⟩ := boundary (p:=q) ne (mode n)
    exact ⟨x,y,z,he,hn,(if_pos e).mpr h⟩
  by_cases hn : Hard n
  · have n3 : (3:ZMod q)≠0 := by
      rw [Ne,←Nat.cast_ofNat (n:=3), ZMod.natCast_eq_zero_iff,
        Nat.prime_dvd_prime_iff_eq hq Nat.prime_three]
      exact ne
    refine ⟨1,-1,0,by ring,?_,?_⟩
    · convert n3 using 1;ring
    · simp [e,hn]
  · exact ⟨1,0,-1,by ring,by simp,by simp [e,hn]⟩

def Row (n : ℤ) (p q : ℕ) (a b : ℤ) : Prop :=
  if q=3 then AtThree n p a b else q∈n.natAbs.primeFactors → AtPrime n p q a b

theorem local_row (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (hq : q.Prime) (p j : ℕ) :
    ∃ a b z : ℤ, Row n p q a b ∧ a^3+b^3+z^3 ≡ n [ZMOD (q:ℤ)^j] := by
  by_cases e : q=3
  · subst q
    simpa only [Row,if_true,Nat.cast_ofNat] using three_precision hn p j
  by_cases hq' : q∈n.natAbs.primeFactors
  · obtain ⟨x,y,z,eq,h⟩ := residue hq e p n
    have d : (q:ℤ)∣n := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hq')
    rw [←(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d] at eq
    obtain ⟨a,b,c,ha,hb,hc⟩ := lift_xyz hq e j eq h.1
    exact ⟨a,b,c,by rw [Row,if_neg e];intro _;rw [ha,hb];exact h,hc⟩
  have ne := pow_ne_zero j hq.ne_zero
  let : NeZero (q^j) := ⟨ne⟩
  obtain ⟨x,y,z,eq⟩ := (LocalSolutions.finite_iff n).mpr hn (q^j) ne
  refine ⟨x.val,y.val,z.val,by simp [Row,e,hq'],?_⟩
  rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff]
  simpa using eq.symm

#print axioms local_row
end ThreeCubesResearch.CubicPatch
