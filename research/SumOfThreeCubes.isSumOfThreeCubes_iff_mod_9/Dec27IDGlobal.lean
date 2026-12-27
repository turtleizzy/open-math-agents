import Dec27IDSource
import Dec27IDMark

/-! Prime totals for the four-cube conics. The supply of pencils is
unconditional. An integral point on one of the indicated conics gives
a representation at the prescribed level. -/

namespace ThreeCubesResearch.ID

variable {c S K p q n : ℤ}

structure Pencil (n c S K : ℤ) : Prop where
  prime : Prime c
  small : 10*S < c
  pos : 0 < S
  odd : c%2=1
  kpos : 0 < K
  bound : K < c^2
  residue : K%4=1
  relation : 4*(n-(S-c)^3)=c*(c^2+3*K)

private theorem cube_mod_three (u : ℤ) : u ≡ u^3 [ZMOD 3] := by
  rw [show (3:ℤ)=↑(3:ℕ) by decide,← ZMod.intCast_eq_intCast_iff,Int.cast_pow]
  generalize (u:ZMod 3) = v
  decide +revert

theorem pencil_of_root (hn : 0 < n) (hs : n < S) (pc : Prime c) (hc : 10*S < c)
    (ho : c%2=1) (hm : S ≡ n [ZMOD 3]) (hd : c ∣ S^3-n) :
    ∃ K : ℤ, Pencil n c S K := by
  have hS : 0 < S := by omega
  have hp : 0 < c := by omega
  have he : ¬ c ∣ 3 := by
    intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<3) h
    omega
  have ht := (hm.symm.trans (cube_mod_three S)).dvd
  obtain ⟨u,hu⟩ := ht
  rw [hu] at hd
  obtain ⟨v,hv⟩ := (pc.dvd_mul.mp hd).resolve_left he
  rw [hv] at hu
  have hsc : S ≤ S^3 := by
    have h1 : 1 ≤ S := by omega
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (show 1 ≤ S^2 by nlinarith) hS.le : 1*S≤S^2*S) |>.trans_eq (by ring : S^2*S=S^3)
  have hvp : 0 < v := pos_of_mul_pos_right
    (show 0<c*v by omega) hp.le
  have hvb : v ≤ S^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have := mul_le_mul_of_nonneg_right (show S≤c by omega) (sq_nonneg S)
    nlinarith only [this,hu,hsc,hn,hS]
  refine ⟨(c-2*S)^2-4*v,pc,hc,hS,ho,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · have hh : c=2*(c/2)+1 := by omega
    rw [hh,show (2*(c/2)+1-2*S)^2-4*v=1+4*((c/2-S)^2+(c/2-S)-v) by ring]
    omega
  linear_combination -4*hu

theorem pencils {n : ℕ} (hn : 0<n) (M : ℕ) :
    ∃ c S K : ℤ, (M:ℤ)<S ∧ Pencil n c S K := by
  obtain ⟨S,c,hM,hS,hc,hp,hm,hd⟩ := small_cube_root hn 10 M
  have hc' : Prime (c:ℤ) := by rw [Int.prime_iff_natAbs_prime,Int.natAbs_natCast];exact hp
  have ho : (c:ℤ)%2=1 := by
    have := hp.eq_two_or_odd
    omega
  obtain ⟨K,hK⟩ := pencil_of_root (by exact_mod_cast hn : (0:ℤ)<n)
    (by exact_mod_cast hS : (n:ℤ)<S) hc' (by exact_mod_cast hc) ho
    (by exact_mod_cast Int.natCast_modEq_iff.mpr hm) hd
  exact ⟨c,S,K,by exact_mod_cast hM,hK⟩


def Center (p q c : ℤ) : Prop :=
  p+q=c ∧ p*q%4=2 ∧ c≤3*p ∧ c≤3*q

theorem Pencil.center (h : Pencil n c S K) :
    Center (4*(c/8)+2) (c-(4*(c/8)+2)) c := by
  have h1 := h.pos
  have h2 := h.small
  have h3 := h.odd
  let k := c/8
  let v := c/2-2*k-1
  change Center (4*k+2) (c-(4*k+2)) c
  unfold Center
  refine ⟨by omega,?_,by unfold k;omega,by unfold k;omega⟩
  rw [show c-(4*k+2)=2*v+1 by unfold v;omega]
  rw [show (4*k+2)*(2*v+1)=2+4*(k*(2*v+1)+v) by ring]
  omega

theorem Pencil.mark_solution (h : Pencil n c S K) (hc : Center p q c) :
    Mark p q c K ↔ ∃ x y : ℤ, x+y=c ∧ 0<x ∧ 0<y ∧ n=x^3+y^3+(S-c)^3 := by
  have hs := h.pos
  have hsmall := h.small
  have hc0 : 0 < c := by omega
  have hk := h.bound
  obtain ⟨hpq,hr,hp,hq⟩ := hc
  have h8 : K < 8*p*q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]
  rw [mark_gap h.prime (by omega) (by omega) hpq hr h.residue h8]
  have hE := h.relation
  constructor
  · rintro ⟨A,hA⟩
    have ho := h.odd
    have hA' : A%2=1 := by
      have hm := h.residue
      have hm' : A^2%2=1 := by omega
      rw [sq,Int.mul_emod] at hm'
      have : A%2=0 ∨ A%2=1 := by omega
      rcases this with hh|hh
      · rw [hh] at hm';contradiction
      exact hh
    let x := (c+A)/2
    have hx : A=2*x-c := by unfold x;omega
    rw [hA,hx] at hE hk
    refine ⟨x,c-x,by omega,?_,?_,?_⟩
    · nlinarith
    · nlinarith
    linarith only [hE]
  rintro ⟨x,y,hxy,_,_,hn⟩
  refine ⟨x-y,?_⟩
  rw [hn,←hxy] at hE
  apply mul_left_cancel₀ (show 3*c≠0 by omega)
  rw [←hxy]
  linear_combination -hE

theorem Pencil.solves (h : Pencil n c S K) (hc : Center p q c) (hM : Mark p q c K) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨x,y,_,_,_,he⟩ := (h.mark_solution hc).mp hM
  exact ⟨x,y,S-c,he⟩

#print axioms Pencil.center
#print axioms Pencil.mark_solution
#print axioms Pencil.solves
#print axioms pencils
end ThreeCubesResearch.ID
