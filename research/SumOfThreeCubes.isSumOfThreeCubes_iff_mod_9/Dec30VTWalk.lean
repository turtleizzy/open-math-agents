import Dec30VTThin

/-! Two entries that vanish at a prime remain so on arbitrary paths of the indicated types. -/
namespace ThreeCubesResearch.VT.Ban

open CubeDetect Filter Topology Bridge.Reflect

set_option maxHeartbeats 2200000

def Pair (p a b c : ℤ) :=
  (p∣a ∧ p∣b) ∨ (p∣b ∧ p∣c) ∨ (p∣c ∧ p∣a)

inductive Path (a b c : ℤ) : ℤ → ℤ → ℤ → Prop
  | start : Path a b c a b c
  | turn {x y z} : Path a b c x y z → Path a b c y z x
  | flip {x y z} : Path a b c x y z → Path a b c y x z
  | multiply {x y z i j k} : Path a b c x y z →
      x∣i → y∣j → z∣k → Path a b c i j k
  | move {x y z i j k d} : Path a b c x y z → x*y*z=d^3 →
      d∣i-x → d∣j-y → d∣k-z → Path a b c i j k

variable {p a b c x y z u d m n : ℤ}

theorem Path.parameters (h : Path a b c x y z) (f g : ℤ) :
    Path a b c (x*f*g) (y*f^2) (z*g^2) :=
  h.multiply (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem Pair.root (h : Pair p x y z) (q : Prime p) (e : x*y*z=d^3) : p∣d := by
  apply q.dvd_of_dvd_pow (n:=3)
  rw [←e]
  rcases h with i|i|i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left i.1 _) _
  · exact dvd_mul_of_dvd_right i.2 _
  exact dvd_mul_of_dvd_right i.1 _

theorem Path.keep (h : Path a b c x y z) (i : Pair p a b c) (q : Prime p) :
    Pair p x y z := by
  induction h with
  | start => exact i
  | turn _ ih | flip _ ih => unfold Pair at *;tauto
  | multiply _ l m k ih =>
    rcases ih with r|r|r
    · exact .inl ⟨r.1.trans l,r.2.trans m⟩
    · exact .inr (.inl ⟨r.1.trans m,r.2.trans k⟩)
    exact .inr (.inr ⟨r.1.trans k,r.2.trans l⟩)
  | move _ e l m k ih =>
    have w := ih.root q e
    have lift {r s : ℤ} (b : p∣r-s) (v : p∣s) : p∣r := (dvd_sub_left v).mp b
    rcases ih with r|r|r
    · exact .inl ⟨lift (w.trans l) r.1,lift (w.trans m) r.2⟩
    · exact .inr (.inl ⟨lift (w.trans m) r.1,lift (w.trans k) r.2⟩)
    exact .inr (.inr ⟨lift (w.trans k) r.1,lift (w.trans l) r.2⟩)

def Rise (m n : ℤ) :=
  ∃ a b c x y z : ℤ, n-m∣m*a*b ∧ n-m∣m*b*c ∧ n-m∣m*c*a ∧
    Path a b c (x^3) (y^3) (z^3) ∧ x^3+y^3+z^3=n

theorem Rise.pass (h : Rise m n) : Ban.pass m (n-m) := by
  obtain ⟨a,b,c,x,y,z,l,j,k,t,e⟩ := h
  intro p g r
  have v := Nat.prime_iff_prime_int.mp g.1
  have u : ¬(p:ℤ)∣m := by
    intro i
    exact g.2.2 0 (by rw [zero_pow (by decide : (3:ℕ)≠0),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr i])
  have cond {a b : ℤ} (s : n-m∣m*a*b) : (p:ℤ)∣a ∨ (p:ℤ)∣b := by
    rw [mul_assoc] at s
    exact v.dvd_or_dvd ((v.dvd_or_dvd (r.trans s)).resolve_left u)
  have w : Pair p a b c := by
    have := cond l
    have := cond j
    have := cond k
    unfold Pair
    tauto
  have done {f : ℤ} (i : (p:ℤ)∣n-f^3) : False := by
    have s : f^3≡m [ZMOD p] :=
      Int.modEq_of_dvd (by rw [show m-f^3=(n-f^3)-(n-m) by ring];exact dvd_sub i r)
    exact g.2.2 f (by rw [←Int.cast_pow,ZMod.intCast_eq_intCast_iff];exact s)
  rcases t.keep w v with i|i|i
  · apply done (f:=z)
    rw [←e,add_sub_cancel_right]
    exact dvd_add i.1 i.2
  · apply done (f:=x)
    rw [show n-x^3=y^3+z^3 by linarith]
    exact dvd_add i.1 i.2
  apply done (f:=y)
  rw [show n-y^3=z^3+x^3 by linarith]
  exact dvd_add i.1 i.2

theorem sparse (h : Noncube m) :
    Tendsto (freq (fun n : ℕ => Rise m n)) atTop (𝓝 0) :=
  offset (-m) h (by intro n i;rw [←sub_eq_add_neg];exact i.pass)

#print axioms Path.keep
#print axioms Rise.pass
#print axioms sparse

end ThreeCubesResearch.VT.Ban
