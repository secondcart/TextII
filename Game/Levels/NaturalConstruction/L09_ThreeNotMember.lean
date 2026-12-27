import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 9
Title "3 は 0、1、2 のどれでもない"

Introduction "
3 が自分の元のどれかと同じなら、どんな所属が生じますか。ここでは、どの対象も自分自身に属さないことを `hNo` として仮定します。

左辺の 3 は型 `U` の対象です。右辺の三つを集めた集合には Lean の `∈` を使います。
"

/-- 3 は 0、1、2 のどれでもない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  Hint "3 が三つの候補のどれかだと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "挿入と一点集合の所属条件で、仮定を等式の選言に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at {h}`"
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  Hint "`{hNo}` を 3 に使い、自己所属を示せばよい形にします。"
  Hint (hidden := true) "入力例　`apply {hNo} (TextII.threeOf {z} {s})`"
  apply hNo (TextII.threeOf z s)
  Hint "3 への所属には第5問の同値のどちらの向きが使えますか。"
  Hint (hidden := true) "入力例　`apply (TextII.memThree {E} {z} {s} {hz} {hs} (TextII.threeOf {z} {s})).mpr`"
  apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr
  Hint "仮定を 0、1、2 に等しい三つの場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with h0 | h1 | h2`"
  rcases h with h0 | h1 | h2
  Hint "0 の等式は内側の選言でも左側です。"
  Hint (hidden := true) "入力例　`exact Or.inl (Or.inl {h0})`"
  exact Or.inl (Or.inl h0)
  Hint "1 の等式は外側の左、内側の右です。"
  Hint (hidden := true) "入力例　`exact Or.inl (Or.inr {h1})`"
  exact Or.inl (Or.inr h1)
  Hint "2 の等式は外側の右に直接入ります。"
  Hint (hidden := true) "入力例　`exact Or.inr {h2}`"
  exact Or.inr h2

NewTheorem TextII.threeNotMember
DisabledTheorem TextII.threeNotMember

Conclusion "
### 証明を振り返る
3 が 0、1、2 のどれかなら、第5問の所属条件により 3 が 3 自身に属します。`hNo` に反するので、3 は三つのどれとも一致しません。
"
