import Dec30VTNTest

/-! An integral quartic in the residue 12 modulo 27 and the matching cubic norm. -/
namespace ThreeCubesResearch.VT.Quart

open NX.Toric NTest

set_option maxHeartbeats 2200000

def Z (j : ℤ) := 81*j+44
def U (j : ℤ) := 167154601153869594951638400*j+90800030256422989852663340
def V : ℤ := -320917793840

def A (j : ℤ) := V^3 * Z j^2
def C (j : ℤ) := Z j * U j^3
def D (j : ℤ) := V * Z j * U j
def level (j : ℤ) := A j + 1 + C j

def a (j : ℤ) := 5930907421380547200*Z j+9
def b (j : ℤ) := 18572733461541066105737600*Z j+23723180
def c : ℤ := 7544198628960

variable (j : ℤ)

theorem identity : N (a j) (b j) c (Z j) = 729*level j := by
  unfold N a b c level A C V U Z
  ring

theorem combine : -721228*c-406615666683*(3*b j-9394549*a j)=3 := by
  unfold a b c
  ring

theorem row : Row (level j) (A j) 1 (C j) (D j) :=
  ⟨rfl,by unfold A C D;ring⟩

theorem primitive : Primitive (A j) 1 (C j) := ⟨0,1,0,by ring⟩

theorem on_class : level j%27=12 ∧ Z j%9=8 := by
  constructor
  · unfold level A C V U Z
    ring_nf
    omega
  unfold Z
  omega

theorem pos (h : 0≤j) : 0<level j := by
  unfold level A C V U Z
  ring_nf
  positivity

theorem higher {i : ℤ} (h : 0 ≤ i) (g : i < j) : level i<level j := by
  let d := j-i
  have k : 0<d := by unfold d;omega
  rw [show j=i+d from by unfold d;omega,←sub_pos]
  unfold level A C V U Z
  ring_nf
  positivity

theorem mixed (h : 0≤j) : Mixed (level j) (A j) 1 (C j) (D j) := by
  have z : 0<Z j := by unfold Z;positivity
  have u : 0<U j := by unfold U;positivity
  have d : D j < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by decide : V<0) z) u
  exact ⟨row j,primitive j,d.ne,mul_neg_of_pos_of_neg
    (mul_pos z (pow_pos u _)) d⟩

theorem coprime : IsCoprime (Z j) (level j) := by
  exact ⟨-V^3*Z j-U j^3,1,by unfold level A C;ring⟩

theorem local_label : Local (3*level j) (Z j) := by
  let w := level j/3
  have h := on_class j
  have cl : w%9=4 := by unfold w;omega
  have eq : 3*w=level j := by unfold w;omega
  have t : IsCoprime 3 w := ⟨-(w/3),1,by omega⟩
  have d : w∣level j := eq ▸ dvd_mul_left w 3
  have g : Local w (Z j) := by
    apply local_norm (a:=a j) (b:=b j) (c:=c) (by omega) t
      ((coprime j).of_isCoprime_of_dvd_right d)
    · rw [identity]
      exact dvd_mul_of_dvd_right d _
    intro p hp u r
    have k : (p:ℤ)∣3 := by
      rw [←combine j]
      exact dvd_sub (dvd_mul_of_dvd_right r.2.2 _)
        (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right r.2.1 _)
          (dvd_mul_of_dvd_right r.1 _)) _)
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (t.isUnit_of_dvd' k u)
  have i : Local 3 (Z j) := by
    simpa using (three (show 9 ∣ -Z j-1 by omega)).neg
  rw [←eq]
  exact (i.crt g t).tripled (dvd_mul_right _ _)

theorem full (h : 0≤j) : Full (3*level j) (A j) 1 (C j) (D j) := by
  obtain ⟨l,m,r⟩ := (row j).nz (mixed j h).dn
  have t := local_label j
  exact ⟨⟨l,by unfold A;rw [sq];exact (t.mul t).scale V⟩,
    ⟨m,by simpa using Local.exact_cube 1 (3*level j)⟩,
    r,by unfold C;rw [mul_comm (Z j)];exact t.scale _⟩

#print axioms identity
#print axioms on_class
#print axioms higher
#print axioms mixed
#print axioms local_label
#print axioms full

end ThreeCubesResearch.VT.Quart
