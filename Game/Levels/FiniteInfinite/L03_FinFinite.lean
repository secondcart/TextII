import Game.Doc.CoreObjects
import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 3
Title "Fin n は有限型"

Introduction "
`Finite α` は有限性を表す命題で、`Fintype α` は全要素の列挙データを持つ型クラスです。`infer_instance` は既存の型クラスの証明を探索します。
"

/-- Fin n は有限型。 -/
Statement (n : ℕ) : Finite (Fin n) := by
  Hint "既に登録された有限性を利用します。"
  Hint (hidden := true) "入力例　`infer_instance`"
  infer_instance

NewDefinition Finite
NewTactic «infer_instance»

Conclusion "
### 証明を振り返る
0 から n 未満までの自然数は有限個しかありません。したがって `Fin n` は、有限集合を番号で表すときの基準になります。
"
