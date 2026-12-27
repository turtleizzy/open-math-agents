import Dec27MxStrong

/-! The two congruences required for a prescribed integral frame,
and the lifting of a simultaneous approximation to a single exact row. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

def Near (n k m X Y Z : ℤ) : Prop :=
  X^3+Y^3+Z^3 ≡ n [ZMOD m] ∧ K X Y Z ≡ k [ZMOD m]

def All (n k : ℤ) : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∃ X Y Z : ℤ, Near n k m X Y Z

def scale (n k N : ℤ) := 3*(n+3*k)^2*(3*(k*N))

variable {m n k X Y Z M N A B U : ℤ}

theorem Near.reduce (h : Near n k M X Y Z) (d : m∣M) :
    Near n k m X Y Z := ⟨h.1.of_dvd d,h.2.of_dvd d⟩

theorem cut (e : B ≡ A*U [ZMOD A*N]) :
    ∃ v : ℤ, A*v=B ∧ v ≡ U [ZMOD N] := by
  obtain ⟨i,hi⟩ := e.dvd
  exact ⟨U-N*i,by linear_combination hi,Int.modEq_iff_dvd.mpr ⟨i,by ring⟩⟩

theorem Near.row (h : Near n k M X Y Z) :
    Q X Y Z*(X+Y-Z) ≡ Z^3+(n+3*k) [ZMOD M] := by
  refine (from_eq ?_).trans ((h.1.add (h.2.mul_left 3)).add_left (Z^3))
  unfold K Q
  ring

structure Ready (n k N X Y Z : ℤ) where
  q : ℤ
  r : ℤ
  z : ℤ
  v : ℤ
  h : ℤ
  row : Flex n k q z r v
  norm : k*h=Norm (z+r) z v
  zmod : z≡Z [ZMOD N]
  rmod : r≡X+Y-Z [ZMOD N]
  vmod : v≡X*(X+Y) [ZMOD N]
  hmod : h≡-(X+Y) [ZMOD N]
  clean : Clean N ((n+3*k)^2-q^3) z

theorem ready (nN : N≠0) (nk : k≠0) (na : n+3*k≠0)
    (h3 : 3∣N) (hk : k∣N) (ha : n+3*k∣N)
    (o : Near n k ((scale n k N)^3) X Y Z) : Nonempty (Ready n k N X Y Z) := by
  let M := scale n k N
  have nm : M≠0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 na))
    (mul_ne_zero (by decide) (mul_ne_zero nk nN))
  have sm : Supported N M := by
    intro d hd
    exact ((coprime_factor hd h3).mul_left (coprime_factor hd ha).pow_left).mul_left
      ((coprime_factor hd h3).mul_left ((coprime_factor hd hk).mul_left hd))
  obtain ⟨q,r,z,eq,hq,hr,hz,cl⟩ := strong nm (dvd_mul_right _ _) na o.row
  have d₃ : 3*(k*N)∣M := dvd_mul_left _ _
  have d₂ : k*N∣M := (dvd_mul_left _ _).trans d₃
  have d₁ : N∣k*N := dvd_mul_left _ _
  have dM := dvd_pow_self M (by decide : 3≠0)
  have es : r^2+3*r*z-q ≡ 3*(X*(X+Y)) [ZMOD 3*(k*N)] := by
    refine ((((hr.pow 2).add ((hr.mul_left 3).mul hz)).sub (hq.of_dvd dM)).of_dvd d₃).trans ?_
    apply from_eq
    unfold Q
    ring
  obtain ⟨v,ev,hv⟩ := cut es
  have he : Norm (z+r) z v ≡ k*(-(X+Y)) [ZMOD k*N] := by
    refine Int.ModEq.trans (b:=Norm (Z+(X+Y-Z)) Z (X*(X+Y))) ?_ ?_
    · have hg := (hz.add hr).of_dvd d₂
      have hz' := hz.of_dvd d₂
      unfold Norm
      exact ((hv.pow 2).sub ((hv.mul hg).mul hz')).add ((hg.mul hz').pow 2)
    rw [←initial_norm]
    exact (o.2.of_dvd (d₂.trans dM)).mul_right _
  obtain ⟨h,eh,hh⟩ := cut he
  exact ⟨⟨q,r,z,v,h,⟨by rw [eq,add_assoc],ev⟩,eh,hz.of_dvd (d₁.trans d₂),
    hr.of_dvd (d₁.trans d₂),hv.of_dvd d₁,hh,fun d hd => cl d (sm hd)⟩⟩

#print axioms ready
end ThreeCubesResearch.GUCone.Approx.Fixed
