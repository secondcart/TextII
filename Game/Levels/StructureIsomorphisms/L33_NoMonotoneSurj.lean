import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 33
Title "正の自然数から整数への順序保存全射はない"

Introduction "
最小元の存在は順序を保つ全射で引き継がれます。正の自然数には最小元があり、整数にはないという違いを使います。

途中で `f TextII.posOne ≤ f TextII.posOne - 1` が分かると、どの条件に使えるでしょうか。
"

/-- 正の自然数から整数への順序保存全射はない。 -/
Statement (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  Hint (strict := true) "1の像より1小さい整数を考えます。最小元の像の性質を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.monotoneImageLeast {f} {hm} {hs} TextII.posOne TextII.posOneLeast ({f} TextII.posOne - 1)`"
  have h := TextII.monotoneImageLeast f hm hs TextII.posOne TextII.posOneLeast (f TextII.posOne - 1)
  Hint (strict := true) "整数が自分自身より1小さい整数以下であることは矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.monotoneImageLeast

Conclusion "
### 紙の証明
正の自然数の最小元は 1 である。順序を保つ全射 f があれば、どの整数もある n の像なので f(1) が整数全体の最小元になるはずである。ところが f(1)−1 はそれより小さい。
"
