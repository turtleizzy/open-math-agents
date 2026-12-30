import Dec29SwitchCoeff
import Dec29SwitchFit
import Dec29SwitchBounds

/-! Extraction of a single small scalar residue from the eleven directions. -/
namespace ThreeCubesResearch.Switch

open ICN.Center

variable {X Y B S T R : ℤ} {J : ℕ}

def Return (X S T : ℤ) :=
  ∃ i j k : ℤ, (i≠0 ∨ j≠0) ∧ |i|≤ X^67546 ∧ |j|≤ X^67546 ∧
    X^592510∣k-(S*i+T*j) ∧ |k| < X^363801

theorem factorial {m : ℤ} (p : 0< m) (b : m≤(J:ℤ)) :
    m∣(J.factorial:ℤ) := by
  have h := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (by omega : 0< m.toNat)
    (by omega : m.toNat≤ J))
  rwa [Int.toNat_of_nonneg p.le] at h

theorem solve (x : 6≤ X) (y : 0< Y) (yx : Y≤ X) (p : 0< R) (r : R≤ X^121266)
    (q : 0< J) (j : (J:ℤ)≤ X) (h : (J.factorial:ℤ)≤ X)
    (b : Bundle (X^592510) S T J (X^87491) (X^417521) R (R*Y)) : Return X S T := by
  have u : 1< X := by omega
  have qp : 0<(J.factorial:ℤ) := by exact_mod_cast Nat.factorial_pos _
  have dif (i l : ℕ) (a : i< l) (c : l≤10) : b.j l-b.j i∣(J.factorial:ℤ) :=
    factorial (sub_pos.mpr (b.inc i l a c)) ((sub_le_self _ (b.jp i (by omega))).trans (b.one l c))
  obtain ⟨D,a,c,d,e,f⟩ := b.parameters (by positivity) (det_size x j) qp dif
  obtain ⟨l,m⟩ := reduce_den u y yx p r qp h e
  obtain ⟨s,t⟩ := b.coefficients d p (by omega) f
  obtain ⟨i,j,ne,hi,hj,⟨v,hv⟩,bd⟩ := small_pair (by positivity) (by positivity) (by positivity)
    d (fit x d m) (reduce_coeff u (by omega) j p d l s) (reduce_coeff u (by omega) j p d l t) a c
  refine ⟨i,j,S*i+T*j+X^592510*v,ne,hi,hj,⟨v,by ring⟩,?_⟩
  apply lt_of_mul_lt_mul_left _ d.le
  rw [show D*|S*i+T*j+X^592510*v| =|(D*S+X^592510*a)*i+(D*T+X^592510*c)*j| by
    rw [←abs_of_pos d,←abs_mul,abs_of_pos d];congr 1;linear_combination -X^592510*hv]
  exact bd

#print axioms solve

end ThreeCubesResearch.Switch
