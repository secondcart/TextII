import Game.Topics.Inference

World "Inference"
Level 4
Title "含意と選言：構成的な方向"

Introduction "
第3回第3問で `(P → Q) ↔ (¬ P ∨ Q)` を証明しました。今回は右から左の向きに注目します。すでに与えられた選言を `rcases` で分けると、それぞれの場合にどうやって `Q` を示せるでしょうか。
"

/-- 含意と選言：構成的な方向。 -/
Statement (P Q : Prop) : (¬ P ∨ Q) → (P → Q) := by
  Hint "選言に加え、含意の前提 P も使えるようにします。"
  Hint (hidden := true) "入力例　`intro h hp`"
  intro h hp
  Hint "選言の左から P の否定が出る場合と、右から Q が出る場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with hnp | hq`"
  rcases h with hnp | hq
  Hint (strict := true) "最初の枝では P と P の否定があるので、矛盾から Q を導けます。"
  Hint (hidden := true) (strict := true) "入力例　`exfalso`"
  exfalso
  Hint "否定に渡すべき証明は何か、P の否定の意味に戻ります。"
  Hint (hidden := true) "入力例　`apply {hnp}`"
  apply hnp
  Hint "先に仮定した P の証明が、否定に必要な引数です。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "右の枝では、すでに選言から Q が得られています。"
  Hint (hidden := true) "入力例　`exact {hq}`"
  exact hq

Conclusion "
### 証明を振り返る
P を仮定します。¬P または Q のうち、¬P が成り立つ場合は矛盾して何でも導け、Q が成り立つ場合はすでに結論です。与えられた選言だけを分けるので排中律は使いません。
"
