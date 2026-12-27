import Dec27UnscaledSwap

/-! An exact product with the desired residue classes. The very same two
transfer ratios will control the two real limits. -/
namespace ThreeCubesResearch.Unscaled
open NormGrid ThreeFactors GUCone.Approx

def period (n m q c l G v : ℤ) :=
  G*(n^2*P c l)*(B n q c l v*m)*(B n q c l (-v)*m)

def avoid (n m q c l G v : ℤ) := period n m q c l G v*(n*h n q c l)

structure Pair (n m q c l G a b e f v x y : ℤ) : Prop where
  good : avoid n m q c l G v ≠ 0
  unit : x*y ≠ 0
  cop : IsCoprime (x*y) (avoid n m q c l G v)
  res : x ≡ bin n a b [ZMOD m] ∧ y ≡ bin n e f [ZMOD m]
  gen : ∃ D R : Vec ℤ, N n D=x ∧ N n R=y ∧ ∃ z, Root n z (mul n D R)

structure Row (n m d q c l v x y t S : ℤ) (A B' C : Vec ℤ) : Prop where
  total : P c l*S=q*top d q c l t
  prod : triple n A B' C=base S 1
  loc : IsCoprime m (N n A) ∧ IsCoprime m (N n B')
  err : val S (N n A) (N n B') ≡ n [ZMOD m]
  fst : B n q c l v*N n A=x*B n q c l t
  snd : B n q c l (-v)*N n B'=y*B n q c l (-t)

variable {n m d q c l G t₀ a b e f v x y : ℤ}

theorem Pair.period_ne (h : Pair n m q c l G a b e f v x y) :
    period n m q c l G v≠0 := left_ne_zero_of_mul h.good

theorem Chart.arrange (H : Chart n m d q c l G t₀ a b e f)
    (hv : v ≡ t₀ [ZMOD G]) (J : Pair n m q c l G a b e f v x y) :
    ∃ g u : ℤ, g≠0 ∧ ∀ t : ℤ, t ≡ u [ZMOD g] →
      ∃ S A B' C, Row n m d q c l v x y t S A B' C := by
  obtain ⟨D,R,hd,hr,z,r⟩ := J.gen
  have E : N n (mul n D R)=x*y := by rw [NormGrid.norm_mul,hd,hr]
  have ok := J.cop
  rw [←E] at ok
  obtain ⟨u,hu⟩ := r.place H.sc ok.of_mul_right_right ok.of_mul_right_left v
  have nr : N n (mul n D R)≠0 := E.symm ▸ J.unit
  refine ⟨_,u,mul_ne_zero J.period_ne nr,fun t ht => ?_⟩
  obtain ⟨h0,hL⟩ := hu t ht
  have ge := h0.of_dvd (show G ∣ period n m q c l G v by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have pe := h0.of_dvd (show n^2*P c l ∣ period n m q c l G v by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have ve := h0.of_dvd (show B n q c l v*m ∣ period n m q c l G v by
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have we := h0.of_dvd (show B n q c l (-v)*m ∣ period n m q c l G v by
    exact dvd_mul_left _ _)
  obtain ⟨S,hS,s⟩ := H.good t (ge.trans hv)
  obtain ⟨Z,hZ,_⟩ := H.good v hv
  obtain ⟨F,T,et,rfl,u₁,k₁⟩ := side_div ve D
  obtain ⟨Q,U,eu,rfl,u₂,k₂⟩ := side_div we.neg R
  obtain ⟨W,hW⟩ := replace_left (near_left pe) (H.sc.product hZ)
  have cp : IsCoprime (N n (mul n D R)) (n^2*P c l) :=
    ok.of_mul_right_left.of_mul_right_left.of_mul_right_left.of_mul_right_right
  obtain ⟨C,hC⟩ := r.divide nr cp hW hL
  rw [←hC] at hW
  rw [hd] at u₁ k₁
  rw [hr] at u₂ k₂
  have v₁ := u₁.trans J.res.1
  have v₂ := u₂.trans J.res.2
  refine ⟨S,_,_,C,hS,?_,⟨coprime_mod v₁ s.ux,coprime_mod v₂ s.uy⟩,
    (val_congr (Int.ModEq.refl _) v₁ v₂).trans s.eq,k₁,k₂⟩
  exact exchange (mul_ne_zero (pow_ne_zero 2 H.hn) H.np) hW
    (by rw [et,eu];exact H.sc.product hS)

#print axioms Chart.arrange
end ThreeCubesResearch.Unscaled
