import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 33
Title "総仕上げ：逆方向のEmbeddingも存在しない"

Introduction "総仕上げ：逆方向のEmbeddingも存在しない。定義と仮定の意味を確認しながら証明しましょう。"

/-- 総仕上げ：逆方向のEmbeddingも存在しない。 -/
Statement (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  Hint "逆方向の単射を備えた写像が存在すると仮定します。"
  intro h
  Hint "Embedding e を取り出します。"
  rcases h with ⟨e⟩
  Hint "その単射性が前問の結論に矛盾します。"
  exact TextII.cantorNoReverseInj e e.injective

NewTheorem TextII.cantorNoReverseInj TextII.cantorNoReverseEmbedding

Conclusion "第IV部の総仕上げです。次は素朴な集合論の限界とRussellの逆理を学びます。"
