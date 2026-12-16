import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 27
Title "1は偶数ではない"

Introduction "
偶数の範囲に乗法の単位元の候補 1 が入るかを確かめます。もし 1 = 2n なら、左辺と右辺の偶奇は一致するでしょうか。
"

/-- 1は偶数ではない。 -/
Statement : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  Hint (strict := true) "1が偶数と仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "2倍して1になる整数を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨n, hn⟩`"
  rcases h with ⟨n, hn⟩
  Hint (strict := true) "そのような整数は存在しません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.doubleNotMul

Conclusion "
### 紙の証明
整数 n が 0 以下なら 2n も 0 以下であり、n が 1 以上なら 2n は 2 以上になる。この二つの場合で整数を尽くすから、2n が 1 になることはない。
"
