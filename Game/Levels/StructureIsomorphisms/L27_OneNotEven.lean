import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 27
Title "1 は偶数ではない"

Introduction "
第26問と異なる写像も調べたいところです。整数の乗法の単位元 1 は、偶数の中にもあるでしょうか。
"

/-- 1 は偶数ではない。 -/
Statement : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  Hint "1 が偶数だと仮定しましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "偶数であることを表す整数と等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨n, hn⟩`"
  rcases h with ⟨n, hn⟩
  Hint "その等式を満たす整数がないことを確かめましょう。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.doubleNotMul

Conclusion "
### 紙の証明
ある整数 `n` について `1 = 2 * n` と仮定します。`n ≤ 0` なら右辺は 0 以下、`n ≥ 1` なら 2 以上です。どちらも 1 にはならないので、1 は偶数ではありません。
"
