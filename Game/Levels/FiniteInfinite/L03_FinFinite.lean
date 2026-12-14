import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 3
Title "Fin n は有限型"

Introduction "Finite α は有限性を表す命題で、Fintype α は全要素の列挙データを持つ型クラスです。infer_instance は既存の型クラスの証明を探索します。"

/-- Fin n は有限型。 -/
Statement (n : ℕ) : Finite (Fin n) := by
  Hint "`infer_instance` で既に登録された有限性を利用します。"
  infer_instance

NewTactic «infer_instance»

Conclusion "Finite は具体的な列挙を保持しません。"
