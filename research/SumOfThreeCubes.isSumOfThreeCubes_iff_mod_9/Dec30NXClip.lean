import Dec30NXFlag
import Dec29FXUnitaryNorm
import Dec26AdjFactor

/-! The companion column determines an isotropic vector and all three minors. -/

namespace ThreeCubesResearch.NX
open NormGrid

set_option maxHeartbeats 2000000

variable {R : Type*} [CommRing R]

def block (n : R) (h d : Vec R) := mul n h (adj n d)

theorem adj_block (n : R) (h d : Vec R) :
    adj n (block n h d) = sc (N n d) (block n d h) := by
  rw [block,Factors.adj_mul,adj_twice,NormGrid.mul_comm,mul_sc,block]

theorem orth_block (n : R) (h d : Vec R) :
    (mul n (block n h d) (block n d h)).t = 0 := by
  rw [block,block,←Factors.assoc,adj_cancel,mul_sc,NormGrid.mul_comm,FX.Unitary.mul_adj]
  simp [sc]

def clip (w t x b d : R) (U : Vec R) : Vec R :=
  ⟨d*(U.s-w*x*U.t),b*d*U.t,U.r+t*x*U.s+w*x^2*U.t⟩

def turn (n : R) (U : Vec R) : Vec R := ⟨n*U.t,U.r,U.s⟩

variable {w t x y z n b d p : R} {U V : Vec R}

theorem isotropic (s : w+t+1=0) (r : w*t=1)
    (h : U.r*V.t+U.s*V.s+U.t*V.r=0) :
    let L := clip w t x b d U
    let K := clip t w x d b V
    L.r*K.r+L.s*K.t+L.t*K.s=0 := by
  simp only [clip]
  linear_combination b*d*h+b*d*x^2*U.t*V.t*(s+r)

theorem lifted (s : w+t+1=0) (r : w*t=1)
    (level : x^3+(y+z)*b*d=n) (db : y+w*z=b) (dd : y+t*z=d)
    (ad : adj n U = sc (p*b) V) :
    let L := clip w t x b d U
    let K := clip t w x d b V
    Edge w t L.r L.s L.t K.r K.s K.t x y z (p*b*d) := by
  let L := clip w t x b d U
  let I := clip w t x b d (turn n U)
  have c₁ : x*L.r+d*L.t = I.r := by
    simp only [L,I,clip,turn]
    linear_combination d*x*U.s*s
  have c₂ : b*L.r+w*x*L.s = I.s := by simp only [L,I,clip,turn]; ring
  have c₃ : (y+z)*L.s+t*x*L.t = I.t := by
    have t2 : t^2=w := FX.Unitary.omega_sq (by rw [add_comm t w]; exact s)
      (by rw [_root_.mul_comm]; exact r)
    simp only [L,I,clip,turn]
    linear_combination U.t*level + U.t*x^3*r + x^2*U.s*t2
  have a₁ := congrArg Vec.r ad
  have a₂ := congrArg Vec.s ad
  have a₃ := congrArg Vec.t ad
  simp only [adj,sc] at a₁ a₂ a₃
  change Edge w t L.r L.s L.t _ _ _ x y z (p*b*d)
  constructor
  · rw [db]
    calc
      _ = L.s*I.t-L.t*I.s := by rw [←c₃,←c₂]; ring
      _ = _ := by
        simp only [L,I,clip,turn]
        linear_combination b*d*(a₂-t*x*a₃)
  · rw [dd]
    calc
      _ = L.t*I.r-L.r*I.t := by rw [←c₁,←c₃]; ring
      _ = _ := by
        simp only [L,I,clip,turn]
        linear_combination d*(a₁+w*x*a₂+t*x^2*a₃) - d*x^2*(U.s^2-U.r*U.t)*(s+r)
  · rw [db,dd]
    calc
      _ = L.r*I.s-L.s*I.r := by rw [←c₂,←c₁]; ring
      _ = _ := by
        simp only [L,I,clip,turn]
        linear_combination b*d^2*a₃

#print axioms adj_block
#print axioms orth_block
#print axioms isotropic
#print axioms lifted

end ThreeCubesResearch.NX
