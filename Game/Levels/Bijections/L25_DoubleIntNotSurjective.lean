import Game.Topics.Bijections

World "Bijections"
Level 25
Title "整数の二倍は全射でない"

Introduction "
第24問では出力から元の整数を区別できました。では、どの整数も出力として実現できますか。方程式 `2 * n = y` が整数解を持つ条件を考えます。
"

/-- 整数の二倍は全射でない。 -/
Statement : ¬ Function.Surjective TextII.doubleInt := by
  Hint "全射だと仮定します。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "整数を 2 倍しても届かない値はどれでしょうか。全射性 {hf} をその値に適用しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} 1 with ⟨n, hn⟩`"
  rcases hf 1 with ⟨n, hn⟩
  Hint "仮定 {hn} を整数 {n} の 2 倍についての等式に直しましょう。"
  Hint (hidden := true) "入力例　`change 2 * {n} = 1 at {hn}`"
  change 2 * n = 1 at hn
  Hint "両辺の偶奇に注目します。この等式に整数解はありますか。"
  Hint (hidden := true) "入力例　`omega`"
  omega

Conclusion "
### 紙の証明
もし全射なら整数 1 に対応する整数 n があり、2n = 1 です。左辺は偶数、右辺は奇数なので矛盾します。単射であることだけでは全射性は従いません。

### 紙で考える課題

整数から整数、実数から実数、整数から偶数全体への三つの写像を、どれも「2 倍する」と定めます。それぞれの単射性と全射性を表にし、理由も書いてください。
"
