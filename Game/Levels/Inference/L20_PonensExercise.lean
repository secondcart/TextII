import Game.Topics.Inference

World "Inference"
Level 20
Title "前向き推論で二つの含意をつなぐ"

Introduction "
`P` から `R` へ進む途中で、どの命題を示せばよいでしょうか。第10問の前向き推論と第11問の `have` を組み合わせ、途中の結論に名前を付けてみましょう。
"

/-- 前向き推論で二つの含意をつなぐ。 -/
Statement (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by
  Hint "矢印を外側から読み、二つの含意と出発点の証明を順に受け取ります。"
  Hint (hidden := true) "入力例　`intro hpq hqr hp`"
  intro hpq hqr hp
  Hint (strict := true) "最初の含意に出発点の証明を渡すと、次の含意の前件が得られます。これに名前を付けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hq : {Q} := {hpq} {hp}`"
  have hq : Q := hpq hp
  Hint "二つ目の含意に、今得た中間の結論を渡しましょう。"
  Hint (hidden := true) "入力例　`exact {hqr} {hq}`"
  exact hqr hq

Conclusion "
### 紙の証明
`P → Q` と `Q → R` が成り立つとし、`P` を仮定します。まず `P → Q` と `P` に前件肯定を使って `Q` を得ます。次に、`Q → R` とこの `Q` にもう一度前件肯定を使って `R` を得ます。前の推論の結論が、次の推論の前提になっています。
"
