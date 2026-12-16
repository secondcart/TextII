import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 33
Title "総仕上げ：逆方向のEmbeddingも存在しない"

Introduction "
冪集合から元の集合へ単射があると仮定します。符号を元の部分集合に戻す操作が作れれば、禁止されている全射が得られます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 総仕上げ：逆方向のEmbeddingも存在しない。 -/
Statement (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  Hint (strict := true) "逆方向の単射を備えた写像が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "Embedding e を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "その単射性が前問の結論に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorNoReverseInj {e} {e}.injective`"
  exact TextII.cantorNoReverseInj e e.injective

NewTheorem TextII.cantorNoReverseInj TextII.cantorNoReverseEmbedding

Conclusion "
### 証明を振り返る
埋め込みを一つ与えれば、その中から単射を取り出せます。逆向きの単射の不存在から、逆向きの埋め込みも存在しません。
"
