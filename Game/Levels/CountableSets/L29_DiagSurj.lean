import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 29
Title "対角線の番号付けは全射"

Introduction "
第28問で番号を一つずつ増やせると分かりました。全射性を示すために、最初の番号を持つ組を自分で探してみましょう。
"

/-- 対角線の番号付けは全射。 -/
Statement : Function.Surjective TextII.diagCode := by
  Hint "全射の定義を開きます。各番号に原像があることが帰納する命題です。"
  Hint (hidden := true) "入力例　`unfold Function.Surjective`"
  unfold Function.Surjective
  Hint "番号について帰納法を使い、最初の番号と次の番号を扱いましょう。"
  Hint (hidden := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint "最初の対角線の先頭はどの組でしょうか。"
  Hint (hidden := true) "入力例　`exact ⟨(0, 0), rfl⟩`"
  exact ⟨(0, 0), rfl⟩
  Hint "今の番号の原像から次の原像を作った第28問を使います。"
  Hint (hidden := true) "入力例　`exact TextII.diagSurjStep`"
  exact TextII.diagSurjStep

NewTheorem TextII.diagSurjStep

Conclusion "
### 証明を振り返る
組 (0, 0) は番号 0 を持ちます。第28問で任意の k から k + 1 へ進めるので、帰納法によりすべての自然数に原像があります。
"
