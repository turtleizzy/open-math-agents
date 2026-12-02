import QuarticTangentIndexForm

/-! Pairing-independent integral tangent directions at a rational point. -/
namespace ThreeCubesResearch.TangentBoundaryLattice

open CubicPath TangentPencil CoprimeTangentTransfer QuarticTangentSquareLattice
open SumOfThreeCubes

/-- An integral tangent direction at infinity obtained by subtracting a multiple
of the center from a tangent lift. The lift need not have denominator zero. -/
def InLattice (a b c d u v w : ℤ) : Prop :=
  a^2*u+b^2*v+c^2*w=0 ∧ ∃ e : ℤ, d∣u+e*a ∧ d∣v+e*b ∧ d∣w+e*c

/-- The cubic at infinity divided by d² is an integral numerator of a represented
twist for every vector in the intrinsic lattice, including vectors in a nonsaturated chart. -/
theorem lattice_twist {n a b c d u v w : ℤ} (hd : d ≠ 0)
    (on : a^3+b^3+c^3=n*d^3) (h : InLattice a b c d u v w) :
    ∃ z : ℤ, u^3+v^3+w^3 = d^2*z ∧ IsSumOfThreeCubes (n*z^3) := by
  obtain ⟨orth,e,⟨x,hx⟩,⟨y,hy⟩,t,ht⟩ := h
  let P : Point ℤ := ![a,b,c,d]
  let V : Point ℤ := ![x,y,t,e]
  have hP : On n P := on
  have tg : mix n P V=0 := by
    apply mul_left_cancel₀ hd
    change d*(a^2*x+b^2*y+c^2*t-n*d^2*e)=d*0
    linear_combination orth+e*on-a^2*hx-b^2*hy-c^2*ht
  let Q := third n P V
  have hQ : On n Q := third_on hP tg
  refine ⟨Q 3,?_,Q 0,Q 1,Q 2,hQ.symm⟩
  have ex : u=d*x-e*a := by linarith
  have ey : v=d*y-e*b := by linarith
  have et : w=d*t-e*c := by linarith
  rw [ex,ey,et]
  change (d*x-e*a)^3+(d*y-e*b)^3+(d*t-e*c)^3=d^2*(_*d-3*_*e)
  dsimp [surface,mix,P,V]
  change a^2*x+b^2*y+c^2*t-n*d^2*e=0 at tg
  linear_combination 3*d*e^2*tg-e^3*on

/-- Exact change from the two disjoint pairs chart to the intrinsic boundary coordinates. -/
theorem chart_identity {R : Type*} [CommRing R] {n a b c d : R}
    (on : a^3+b^3+c^3=n*d^3) (s t : R) :
    (d*b^2*s-a*c^2*t)^3+(-d*a^2*s-b*c^2*t)^3+((a^3+b^3)*t)^3 =
      d^2*(a^3+b^3)*move n a b c d s t 3 := by
  rw [denominator]
  linear_combination
    (a^3+b^3)*(a^3+b^3-c^3+n*d^3)*t^3*on

/-- Discriminant of the Fermat cubic restricted to the line spanned by the two
vectors. The six inputs are arbitrary, and only their 2×2 minors matter. -/
theorem boundary_discriminant {R : Type*} [CommRing R] (a b c x y z : R) :
  let A := b*z-c*y
  let B := c*x-a*z
  let C := a*y-b*x
  disc (a^3+b^3+c^3) (3*(a^2*x+b^2*y+c^2*z))
    (3*(a*x^2+b*y^2+c*z^2)) (x^3+y^3+z^3) =
    -27*(A^6+B^6+C^6-2*A^3*B^3-2*B^3*C^3-2*C^3*A^3) := by
  dsimp [disc]; ring

/-- Specialization of the symmetric dual discriminant at plane normal
(a²,b²,c²). On the surface it factors as four signed cube sums. -/
theorem normal_factor {R : Type*} [CommRing R] {n a b c d : R}
    (on : a^3+b^3+c^3=n*d^3) :
    -27*((a^2)^6+(b^2)^6+(c^2)^6-2*(a^2)^3*(b^2)^3-
      2*(b^2)^3*(c^2)^3-2*(c^2)^3*(a^2)^3) =
    27*(n*d^3)*(n*d^3-2*a^3)*(n*d^3-2*b^3)*(n*d^3-2*c^3) := by
  rw [←on]; ring

/-- A column in the intrinsic lattice with last coordinate one completes the
obvious first column to a basis as soon as (a,b) and (c,d) are coprime. -/
theorem basis_of_column {a b c d i j : ℤ} (hd : d ≠ 0) (ab : IsCoprime a b)
    (cd : IsCoprime c d) (col : InLattice a b c d i j 1) (u v w : ℤ) :
    InLattice a b c d u v w ↔
      ∃ x : ℤ, u=d*b^2*x+i*w ∧ v= -d*a^2*x+j*w := by
  obtain ⟨oh,f,⟨n,hn⟩,⟨m,hm⟩,t,ht⟩ := col
  constructor
  · rintro ⟨orth,e,⟨N,hN⟩,⟨M,hM⟩,T,hT⟩
    have df : d∣(e-w*f)*c := ⟨T-w*t,by linear_combination hT-w*ht⟩
    obtain ⟨l,hl⟩ := cd.symm.dvd_of_dvd_mul_right df
    let A := N-w*n-l*a
    let B := M-w*m-l*b
    have ea : u-i*w=d*A := by dsimp [A]; linear_combination hN-w*hn-a*hl
    have eb : v-j*w=d*B := by dsimp [B]; linear_combination hM-w*hm-b*hl
    have dz : a^2*A+b^2*B=0 := by
      apply mul_left_cancel₀ hd
      linear_combination orth-w*oh-a^2*ea-b^2*eb
    obtain ⟨k,l,be⟩ := (ab.pow_left (m:=2)).pow_right (n:=2)
    refine ⟨l*A-k*B,?_,?_⟩
    · linear_combination ea+d*k*dz-d*A*be
    · linear_combination eb+d*l*dz-d*B*be
  · rintro ⟨x,eu,ev⟩
    refine ⟨?_,w*f,⟨b^2*x+w*n,?_⟩,⟨-a^2*x+w*m,?_⟩,⟨w*t,?_⟩⟩
    · rw [eu,ev]; linear_combination w*oh
    · linear_combination eu+w*hn
    · linear_combination ev+w*hm
    · linear_combination w*ht

/-- A full double-base chart, when permitted by its coprimality condition, spans
the entire same intrinsic lattice. It is enough to compare bases to compare any
two such pairings. -/
theorem full_pair_basis {n a b c d : ℤ} (hd : d ≠ 0) (on : a^3+b^3+c^3=n*d^3)
    (hM : a^3+b^3 ≠ 0) (unit : IsCoprime (a^3+b^3) (b^2*d)) :
    ∃ k i j : ℤ, (a^3+b^3)*i=d*b^2*k-a*c^2 ∧
      (a^3+b^3)*j= -d*a^2*k-b*c^2 ∧
      ∀ u v w : ℤ, InLattice a b c d u v w ↔
        ∃ x : ℤ, u=d*b^2*x+i*w ∧ v= -d*a^2*x+j*w := by
  obtain ⟨K,L,be⟩ := unit
  let M := a^3+b^3
  let k := L*a*c^2
  let i := -K*a*c^2
  let j := -c^2*(L*d+K*b)
  have hj : M*j= -d*a^2*k-b*c^2 := by
    dsimp [M,k,j]; linear_combination -b*c^2*be
  have hi : M*i=d*b^2*k-a*c^2 := by
    dsimp [M,k,i]; linear_combination -a*c^2*be
  have cab : IsCoprime a b := ⟨K*a^2,K*b^2+L*b*d,by linear_combination be⟩
  have ccd : IsCoprime c d := ⟨-K*c^2,K*n*d^2+L*b^2,by linear_combination be-K*on⟩
  have col : InLattice a b c d i j 1 := by
    refine ⟨?_,K*c^2,⟨0,?_⟩,⟨-c^2*L,?_⟩,⟨K*n*d^2+L*b^2,?_⟩⟩
    · apply mul_left_cancel₀ hM
      dsimp [M] at hi hj
      linear_combination a^2*hi+b^2*hj
    · dsimp [i]; ring
    · dsimp [j]; ring
    · linear_combination -be+K*on
  exact ⟨k,i,j,hi,hj,basis_of_column hd cab ccd col⟩

/-- A prefix pair line through the center in the reduced surface is a base direction
of the actual tangent construction. This works over rings with nilpotents. -/
theorem line_zero {R : Type*} [CommRing R] {n a b c d x y z e : R}
    (on : a^3+b^3+c^3=n*d^3) (ab : a^3+b^3=0)
    (hb : IsUnit b) (hd : IsUnit d) (vert : d*z=c*e)
    (tg : a^2*x+b^2*y+c^2*z=n*d^2*e) :
    ∀ i, third n ![a,b,c,d] ![x,y,z,e] i = 0 := by
  have hor : b*x=a*y := by
    apply (hb.pow 2 |>.mul hd).mul_right_inj.mp
    linear_combination d*x*ab-d*a*tg+a*c^2*vert+a*e*on-a*e*ab
  obtain ⟨B,bi⟩ := hb.exists_right_inv
  obtain ⟨D,di⟩ := hd.exists_right_inv
  let h := B*y
  let k := D*e
  have ex : x=h*a := by dsimp [h]; linear_combination B*hor-x*bi
  have ey : y=h*b := by dsimp [h]; linear_combination -y*bi
  have ez : z=k*c := by dsimp [k]; linear_combination D*vert-z*di
  have ee : e=k*d := by dsimp [k]; linear_combination -e*di
  have s0 : surface n ![x,y,z,e]=0 := by
    change x^3+y^3+z^3-n*e^3=0
    rw [ex,ey,ez,ee]
    linear_combination (h^3-k^3)*ab+k^3*on
  have m0 : mix n ![x,y,z,e] ![a,b,c,d]=0 := by
    change x^2*a+y^2*b+z^2*c-n*e^2*d=0
    rw [ex,ey,ez,ee]
    linear_combination (h^2-k^2)*ab+k^2*on
  intro i
  simp [third,s0,m0]

/-- Divisors of a coordinate pair-sum can remove a further factor from the
saturated boundary value in the actual represented twist, on the line direction. -/
theorem extra_line_content {n a b c d u v w : ℤ} {m : ℕ} (hd : d≠0) (hm : 0 < m)
    (on : a^3+b^3+c^3=n*d^3) (h : InLattice a b c d u v w)
    (ab : (m:ℤ)∣a^3+b^3) (bb : IsCoprime (m:ℤ) b) (dd : IsCoprime (m:ℤ) d)
    (hw : (m:ℤ)∣w) :
    ∃ k : ℤ, u^3+v^3+w^3=d^2*m*k ∧ IsSumOfThreeCubes (n*k^3) := by
  obtain ⟨orth,e,⟨x,hx⟩,⟨y,hy⟩,z,hz⟩ := h
  let P : Point ℤ := ![a,b,c,d]
  let V : Point ℤ := ![x,y,z,e]
  let Q := third n P V
  have hP : On n P := on
  have tg : mix n P V=0 := by
    apply mul_left_cancel₀ hd
    change d*(a^2*x+b^2*y+c^2*z-n*d^2*e)=d*0
    linear_combination orth+e*on-a^2*hx-b^2*hy-c^2*hz
  have tge : a^2*x+b^2*y+c^2*z=n*d^2*e := sub_eq_zero.mp tg
  have hQ : On n Q := third_on hP tg
  have lift (t : ℤ) (ht : IsCoprime (m:ℤ) t) : IsUnit (t:ZMod m) := by
    obtain ⟨j,l,hbe⟩ := ht
    have hb := congrArg (Int.castRingHom (ZMod m)) hbe
    have hcast : ((m:ℤ):ZMod m)=0 := by simp
    simp only [map_add,map_mul,map_one,hcast,mul_zero,zero_add,Int.coe_castRingHom] at hb
    exact IsUnit.of_mul_eq_one_right _ hb
  have abs0 : (a:ZMod m)^3+b^3=0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ab
    simpa using this
  have w0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hw
  have vert : (d:ZMod m)*z=c*e := by
    have h_cast := congrArg (Int.castRingHom (ZMod m)) hz
    simpa [w0,mul_comm] using h_cast.symm
  have all := line_zero (R:=ZMod m) (n:=(n:ZMod m)) (x:=(x:ZMod m)) (y:=(y:ZMod m))
    (by simpa using congrArg (Int.castRingHom (ZMod m)) on) abs0 (lift _ bb) (lift _ dd)
    vert (by simpa using congrArg (Int.castRingHom (ZMod m)) tge)
  have div (i : Fin 4) : (m:ℤ) ∣ Q i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    fin_cases i
    · simpa [Q,P,V,third,surface,mix] using all 0
    · simpa [Q,P,V,third,surface,mix] using all 1
    · simpa [Q,P,V,third,surface,mix] using all 2
    · simpa [Q,P,V,third,surface,mix] using all 3
  choose q hq using div
  have h0 : Q 0^3+Q 1^3+Q 2^3=n*(Q 3)^3 := hQ
  rw [hq 0,hq 1,hq 2,hq 3] at h0
  have hzm : (m:ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨q 3,?_,q 0,q 1,q 2,?_⟩
  · have ex : u=d*x-e*a := by linarith
    have ey : v=d*y-e*b := by linarith
    have ez : w=d*z-e*c := by linarith
    rw [mul_assoc,←hq 3,ex,ey,ez]
    change (d*x-e*a)^3+(d*y-e*b)^3+(d*z-e*c)^3=d^2*(_*d-3*_*e)
    dsimp [surface,mix,P,V]
    linear_combination 3*d*e^2*tge-e^3*on
  · apply mul_left_cancel₀ (pow_ne_zero 3 hzm)
    linear_combination -h0

/-- A tangent lift whose first three coordinates approximate a multiple of
the center mod m has content at least every joint divisor of n and m². -/
theorem target_lift_content {n a b c d e x y z r m k : ℤ}
    (on : a^3+b^3+c^3=n*d^3) (tg : a^2*x+b^2*y+c^2*z=n*d^2*e)
    (kn : k∣n) (km : k∣m^2)
    (hx : m∣x-r*a) (hy : m∣y-r*b) (hz : m∣z-r*c) (i : Fin 4) :
    k∣third n ![a,b,c,d] ![x,y,z,e] i := by
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Y,hY⟩ := hy
  obtain ⟨Z,hZ⟩ := hz
  obtain ⟨N,hN⟩ := kn
  obtain ⟨M,hM⟩ := km
  have ex : x=r*a+m*X := by linarith
  have ey : y=r*b+m*Y := by linarith
  have ez : z=r*c+m*Z := by linarith
  let J := a*X^2+b*Y^2+c*Z^2
  let T := X^3+Y^3+Z^3
  have hss : surface n ![x,y,z,e] =
      k*(N*(3*r^2*d^2*e-2*r^3*d^3-e^3)+M*(3*r*J+m*T)) := by
    change x^3+y^3+z^3-n*e^3=_
    rw [ex,ey,ez] at tg ⊢
    dsimp [J,T]
    linear_combination 3*r^2*tg-2*r^3*on+(3*r^2*d^2*e-2*r^3*d^3-e^3)*hN+
      (3*r*(a*X^2+b*Y^2+c*Z^2)+m*(X^3+Y^3+Z^3))*hM
  have hqq : mix n ![x,y,z,e] ![a,b,c,d] =
      k*(N*(2*r*d^2*e-r^2*d^3-d*e^2)+M*J) := by
    change x^2*a+y^2*b+z^2*c-n*e^2*d=_
    rw [ex,ey,ez] at tg ⊢
    dsimp [J]
    linear_combination 2*r*tg-r^2*on+(2*r*d^2*e-r^2*d^3-d*e^2)*hN+
      (a*X^2+b*Y^2+c*Z^2)*hM
  unfold third
  rw [hss,hqq]
  apply dvd_sub
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _

/-- A square divisor of the target, coprime to the starting denominator, can
be removed from every output on the corresponding congruence of boundary directions. -/
theorem target_square_twist {n a b c d u v w m r : ℤ} (hd : d≠0) (hm : m≠0)
    (on : a^3+b^3+c^3=n*d^3) (h : InLattice a b c d u v w)
    (mn : m^2∣n) (md : IsCoprime m d) (hu : m∣u-r*a) (hv : m∣v-r*b) (hw : m∣w-r*c) :
    ∃ k : ℤ, u^3+v^3+w^3=d^2*m^2*k ∧ IsSumOfThreeCubes (n*k^3) := by
  obtain ⟨orth,e,⟨x,hx⟩,⟨y,hy⟩,z,hz⟩ := h
  let P : Point ℤ := ![a,b,c,d]
  let V : Point ℤ := ![x,y,z,e]
  let Q := third n P V
  have hP : On n P := on
  have tg : mix n P V=0 := by
    apply mul_left_cancel₀ hd
    change d*(a^2*x+b^2*y+c^2*z-n*d^2*e)=d*0
    linear_combination orth+e*on-a^2*hx-b^2*hy-c^2*hz
  have tge : a^2*x+b^2*y+c^2*z=n*d^2*e := sub_eq_zero.mp tg
  have hQ : On n Q := third_on hP tg
  obtain ⟨A,B,be⟩ := md
  let t := B*(r+e)
  have approx (v x a : ℤ) (lift : v+e*a=d*x) (close : m∣v-r*a) : m∣x-t*a := by
    obtain ⟨j,hj⟩ := close
    refine ⟨A*x+B*j,?_⟩
    dsimp [t]
    linear_combination -x*be-B*lift+B*hj
  have div : ∀ i, m^2 ∣ Q i := target_lift_content on tge mn (dvd_refl _)
    (approx _ _ _ hx hu) (approx _ _ _ hy hv) (approx _ _ _ hz hw)
  choose q hq using div
  have h0 : Q 0^3+Q 1^3+Q 2^3=n*(Q 3)^3 := hQ
  rw [hq 0,hq 1,hq 2,hq 3] at h0
  refine ⟨q 3,?_,q 0,q 1,q 2,?_⟩
  · have ex : u=d*x-e*a := by linarith
    have ey : v=d*y-e*b := by linarith
    have ez : w=d*z-e*c := by linarith
    rw [mul_assoc,←hq 3,ex,ey,ez]
    change (d*x-e*a)^3+(d*y-e*b)^3+(d*z-e*c)^3=d^2*(_*d-3*_*e)
    dsimp [surface,mix,P,V]
    linear_combination 3*d*e^2*tge-e^3*on
  · apply mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero 2 hm))
    linear_combination -h0

#print axioms target_square_twist
#print axioms extra_line_content
#print axioms full_pair_basis
#print axioms lattice_twist
#print axioms chart_identity
#print axioms boundary_discriminant
#print axioms normal_factor
end ThreeCubesResearch.TangentBoundaryLattice
