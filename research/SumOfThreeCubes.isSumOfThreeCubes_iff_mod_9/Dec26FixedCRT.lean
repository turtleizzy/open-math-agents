import Dec26FixedLift

/-! One simultaneous residue of a quadratic modulo 2304.
The constant 256 makes the prescribed value vanish at two and leaves
the prescribed residue unchanged at three. -/
namespace ThreeCubesResearch.Fixed
open Dec26GCIntersect

variable {R : Type*} [CommRing R]

theorem r2 : (2 : ModRed (2:R)) = 0 := by
  simpa only [map_ofNat] using red_self (2:R)

theorem r3 : (3 : ModRed (3:R)) = 0 := by
  simpa only [map_ofNat] using red_self (3:R)

theorem crt {s c x y : R}
    (hx : 2^8 ∣ f s c x) (hy : 3^2 ∣ f s c y) :
    ∃ z : R, 2304 ∣ f s c z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let z := 513*x-512*y
  have h2 : f s c z=256*(a+2*(x-y)*(z+x-s)) := by
    unfold f at *
    unfold z
    linear_combination ha
  have h3 : f s c z=9*(b+57*(x-y)*(z+y-s)) := by
    unfold f at *
    unfold z
    linear_combination hb
  refine ⟨z,57*(a+2*(x-y)*(z+x-s))-2*(b+57*(x-y)*(z+y-s)),?_⟩
  linear_combination 513*h2-512*h3

private theorem dyadic {s c w : R} {n : ℤ}
    (he : 3*s*c=s^3-n) (hw : w^2+w+1=0)
    (hs : (red 2 s)^3=1) (k t : R) :
    ∃ x : R, 2^8 ∣ f s (c-256*t*k^2) x := by
  have q : (2 : ModRed (2:R))=0 := r2
  have u : (3 : ModRed (2:R))=1 := by linear_combination q
  have v : (256 : ModRed (2:R))=0 := by linear_combination 128*q
  have h1 : red 2 s * red 2 c = 1-(n:ModRed (2:R)) := by
    have e := congrArg (red 2) he
    simpa only [map_mul,map_sub,map_intCast,map_pow,map_ofNat,u,one_mul,hs] using e
  have h2 : (red 2 w)^2+red 2 w+1=0 := by
    simpa using congrArg (red 2) hw
  have base (x : R) :
      (2*red 2 x-red 2 s)*red 2 (-s^2)=1 := by
    rw [map_neg,map_pow,q]
    linear_combination hs
  by_cases h : 2 ∣ n
  · obtain ⟨m,rfl⟩ := h
    push_cast at h1
    rw [q,zero_mul,sub_zero] at h1
    have hc : red 2 c = (red 2 s)^2 := by
      linear_combination (red 2 s)^2*h1-red 2 c*hs
    refine lift_power (x:=s*w) 8 ?_ (base _)
    unfold f
    simp only [map_sub,map_mul,map_ofNat,v,hc]
    linear_combination (red 2 s)^2*h2-(red 2 s)^2*red 2 w*q
  · have hm : n = 2*(n/2)+1 := by omega
    have hn : (n:ModRed (2:R))=1 := by
      conv_lhs => rw [hm]
      push_cast
      rw [q,zero_mul,zero_add]
    have hc : red 2 c = 0 := by
      rw [hn,sub_self] at h1
      linear_combination (red 2 s)^2*h1-red 2 c*hs
    refine lift_power (x:=0) 8 ?_ (base _)
    simp [f,v,hc,map_ofNat]

private theorem ternary {s c k : R}
    (hs : red 3 s = 0 ∨ (red 3 s)^2=1)
    (hc : ∃ d : ℤ, red 3 c = d) (hk : (red 3 k)^2=1) :
    ∃ (t : ℤ) (y : R), 3^2 ∣ f s (c-256*(t:R)*k^2) y := by
  have u : (256:ModRed (3:R))=1 := by linear_combination 85*(r3 (R:=R))
  obtain ⟨d,hd⟩ := hc
  rcases hs with h|h
  · refine ⟨d+1,lift_power (x:=-1) (v:=1) 2 ?_ ?_⟩
    · simp only [f,map_neg,map_one,map_add,map_sub,map_mul,map_ofNat,map_intCast,
        map_pow,u,hk,h,hd,Int.cast_add,Int.cast_one]
      ring
    · rw [map_neg,map_one,h]
      linear_combination -(r3 (R:=R))
  · refine ⟨d,lift_power (x:=0) (v:=-s) 2 ?_ ?_⟩
    · simp only [f,map_zero,map_sub,map_mul,map_ofNat,map_intCast,map_pow,u,hk,hd]
      ring
    · rw [map_neg,map_zero]
      linear_combination h

theorem prepare {s c w k : R} {n : ℤ}
    (he : 3*s*c=s^3-n) (hw : w^2+w+1=0)
    (hs : (red 2 s)^3=1)
    (hs' : red 3 s = 0 ∨ (red 3 s)^2=1)
    (hc : ∃ d : ℤ, red 3 c = d) (hk : (red 3 k)^2=1) :
    ∃ (t : ℤ) (z : R), 2304 ∣ f s c z - (t:R)*k^2 := by
  obtain ⟨t,y,hy⟩ := ternary hs' hc hk
  obtain ⟨x,hx⟩ := dyadic he hw hs k t
  obtain ⟨z,hz⟩ := crt hx hy
  refine ⟨256*t,z,?_⟩
  push_cast
  simpa only [f,← add_sub_assoc] using hz

end ThreeCubesResearch.Fixed
