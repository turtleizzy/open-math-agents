import Dec29FXMeshFamily

/-! Integral determinant divisibility for points on several nearby
Taylor lattices. The letters l and K are the common factor of a
distinguished coordinate with the precision and the cluster modulus. -/
namespace ThreeCubesResearch.FX.Cluster
open Stride

variable {l K N G D s b d g t c e : ℤ} {v x y z : Vec}

def Jet (l K : ℤ) (v : Vec) : Prop :=
  l ∣ v 0 ∧ l*K ∣ v 1 ∧ l*K^2 ∣ v 2

theorem Jet.det_dvd (a : Jet l K x) (b : Jet l K y) (c : Jet l K z) :
    (l*K)^3 ∣ det x y z := by
  obtain ⟨⟨x0,hx0⟩,⟨x1,hx1⟩,⟨x2,hx2⟩⟩ := a
  obtain ⟨⟨y0,hy0⟩,⟨y1,hy1⟩,⟨y2,hy2⟩⟩ := b
  obtain ⟨⟨z0,hz0⟩,⟨z1,hz1⟩,⟨z2,hz2⟩⟩ := c
  exact ⟨det ![x0,x1,x2] ![y0,y1,y2] ![z0,z1,z2],by
    simp [det,cross,dot,hx0,hx1,hx2,hy0,hy1,hy2,hz0,hz1,hz2]; ring⟩

theorem Jet.zero (a : Jet l K x) (b : Jet l K y) (c : Jet l K z)
    (small : |det x y z| < (l*K)^3) : det x y z = 0 :=
  MeshSharp.zero_of_small_dvd (a.det_dvd b c) small

/-- Equation (6) of Moving at the lift s, with g and d denoting
the values of the local function and derivative there. -/
def OnPrimal (N G D b s g d : ℤ) (v : Vec) : Prop :=
  ∃ h : ℤ, N^2 ∣ v 1 - (v 0*(b+D*s)+N*D*h) ∧
            N^2 ∣ v 2 - (G*v 0*g+N*G*d*h)

def pull (G D b t c _e : ℤ) (v : Vec) : Vec :=
  ![v 0, v 1-v 0*(b+D*t), v 2-G*v 0*c]

def primalMap (G D b t c e i j : ℤ) (v : Vec) : Vec :=
  let w := pull G D b t c e v
  ![w 0,i*w 1+j*w 2,D*w 2-G*e*w 1]

theorem primalMap_det (G D b t c e i j : ℤ) (x y z : Vec) :
    det (primalMap G D b t c e i j x) (primalMap G D b t c e i j y)
        (primalMap G D b t c e i j z) = (D*i+G*e*j)*det x y z := by
  simp [primalMap,pull,det,cross,dot]
  ring

theorem primal_jet (h : OnPrimal N G D b s g d v)
    (lN : l*K ∣ N) (m : l ∣ v 0) (st : K ∣ s-t) (der : K ∣ d-e)
    (tay : K^2 ∣ g-c-(s-t)*e) (i j : ℤ) :
    Jet l K (primalMap G D b t c e i j v) := by
  obtain ⟨r,⟨u,hu⟩,⟨w,hw⟩⟩ := h
  obtain ⟨n,hn⟩ := lN
  obtain ⟨a,ha⟩ := m
  obtain ⟨p,hp⟩ := st
  obtain ⟨q,hq⟩ := der
  obtain ⟨y,hy⟩ := tay
  have A : pull G D b t c e v 1 = l*K*(a*D*p+n*D*r+l*K*n^2*u) := by
    simp [pull]
    have f : v 1=v 0*(b+D*s)+N*D*r+N^2*u := by linarith [hu]
    rw [f,ha,hn,sub_eq_iff_eq_add.mp hp]
    ring
  have B : pull G D b t c e v 2 =
      l*K*(G*a*(p*e+K*y)+n*G*d*r+l*K*n^2*w) := by
    simp [pull]
    have f : v 2=G*v 0*g+N*G*d*r+N^2*w := by linarith [hw]
    rw [f,ha,hn,sub_eq_iff_eq_add.mp (show g-(c+(s-t)*e)=K^2*y by linarith),hp]
    ring
  refine ⟨⟨a,ha⟩,?_,?_⟩
  · change l*K ∣ i*(pull G D b t c e v 1)+j*(pull G D b t c e v 2)
    rw [A,B]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
      (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  · change l*K^2 ∣ D*(pull G D b t c e v 2)-G*e*(pull G D b t c e v 1)
    rw [A,B,sub_eq_iff_eq_add.mp hq]
    exact ⟨D*G*a*y+D*n*G*q*r+l*n^2*(D*w-G*e*u),by ring⟩

theorem primal_cluster {i j : ℤ}
    (unit : IsCoprime (l*K) (D*i+G*e*j))
    (a : Jet l K (primalMap G D b t c e i j x))
    (a' : Jet l K (primalMap G D b t c e i j y))
    (a'' : Jet l K (primalMap G D b t c e i j z)) : (l*K)^3 ∣ det x y z := by
  have h := a.det_dvd a' a''
  rw [primalMap_det] at h
  exact unit.pow_left.dvd_of_dvd_mul_left h

/-- The coordinates A,B,C in the dual clustering argument. -/
def dualRow (D b : ℤ) (x : Vec) : Vec := ![x 0 + b*x 1,D*x 1,x 2]
def original (D : ℤ) (x : Vec) : Vec := ![x 0,x 1,D*x 2]

def OnDual (N s g d : ℤ) (x : Vec) : Prop :=
  N^2 ∣ x 0 + s*x 1 + g*x 2 ∧ N ∣ x 1 + d*x 2

def dualMap (t c e : ℤ) (v : Vec) : Vec :=
  ![v 2,v 1 + e*v 2,v 0 + t*v 1 + c*v 2]

theorem dual_jet (h : OnDual N s g d v) (lN : l*K ∣ N) (m : l ∣ v 2)
    (st : K ∣ t-s) (der : K ∣ e-d) (tay : K^2 ∣ c-g-(t-s)*d) :
    Jet l K (dualMap t c e v) := by
  obtain ⟨f,f'⟩ := h
  have u : l*K ∣ v 1 + e*v 2 := by
    convert dvd_add (lN.trans f') (mul_dvd_mul m der) using 1 <;> try rfl
    ring
  have w : l*K^2 ∣ v 0 + t*v 1 + c*v 2 := by
    have a : l*K^2 ∣ N^2 := by
      obtain ⟨z,hz⟩ := lN
      exact ⟨l*z^2,by rw [hz]; ring⟩
    have b' : l*K^2 ∣ (v 1 + d*v 2)*(t-s) :=
      (show l*K^2 = l*K*K by ring) ▸ mul_dvd_mul (lN.trans f') st
    convert dvd_add (dvd_add (a.trans f) b') (mul_dvd_mul m tay) using 1 <;> try rfl
    ring
  exact ⟨m,u,w⟩

theorem dualMap_det (D b t c e : ℤ) (x y z : Vec) :
    det (dualMap t c e (dualRow D b x)) (dualMap t c e (dualRow D b y))
      (dualMap t c e (dualRow D b z)) =
      - det (original D x) (original D y) (original D z) := by
  simp [dualMap,dualRow,original,det,cross,dot]
  ring

theorem dual_cluster
    (cop : IsCoprime G (l*K))
    (a : Jet l K (dualMap t c e (dualRow D b x)))
    (a' : Jet l K (dualMap t c e (dualRow D b y)))
    (a'' : Jet l K (dualMap t c e (dualRow D b z)))
    (u : G ∣ D*x 2) (u' : G ∣ D*y 2) (u'' : G ∣ D*z 2) :
    G*(l*K)^3 ∣ det (original D x) (original D y) (original D z) := by
  have d := a.det_dvd a' a''
  rw [dualMap_det,dvd_neg] at d
  apply cop.pow_right.mul_dvd _ d
  simp only [original,det,cross,dot,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val]
  exact dvd_add (dvd_add
    (dvd_mul_of_dvd_left (dvd_sub (dvd_mul_of_dvd_right u' _)
      (dvd_mul_of_dvd_left u _)) _)
    (dvd_mul_of_dvd_left (dvd_sub (dvd_mul_of_dvd_left u _)
      (dvd_mul_of_dvd_right u' _)) _))
    (dvd_mul_of_dvd_right u'' _)

#print axioms Jet.det_dvd
#print axioms primal_jet
#print axioms primal_cluster
#print axioms dual_jet
#print axioms dual_cluster

end ThreeCubesResearch.FX.Cluster
