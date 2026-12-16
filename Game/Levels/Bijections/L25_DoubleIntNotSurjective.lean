import Game.Topics.Bijections

World "Bijections"
Level 25
Title "整数の二倍は全射でない"

Introduction "
出力が重ならない写像でも、終域に届かない元があるかもしれません。反例にはそのような元が一つあれば十分です。

同じ二倍の式でも、実数上と整数上では全射性が異なります。
"

/-- 整数の二倍は全射でない。 -/
Statement : ¬ Function.Surjective TextII.doubleInt := by
  Hint (strict := true) "全射だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "出力 1 を選び、その入力 n が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} 1 with ⟨n, hn⟩`"
  rcases hf 1 with ⟨n, hn⟩
  Hint (strict := true) "二倍写像の定義を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * {n} = 1 at {hn}`"
  change 2 * n = 1 at hn
  Hint (strict := true) "整数の二倍は 1 にはなれません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 紙の証明
もし全射なら整数 1 に対応する整数 n があり、2n = 1 です。左辺は偶数、右辺は奇数なので矛盾します。単射であることだけでは全射性は従いません。
"
