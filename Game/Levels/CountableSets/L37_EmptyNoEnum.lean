import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 37
Title "空集合には自然数からの写像がない"

Introduction "
第36問から非空性を外せない理由を `Fin 0` で調べます。空の型にも番号は付けられますが、自然数を入力とする写像の出力はどこから取れるでしょうか。
"

/-- 空集合には自然数からの写像がない。 -/
Statement : ¬ Nonempty (ℕ → Fin 0) := by
  Hint "写像が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "写像を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "仮定した写像に自然数を一つ入れれば、どの型の元ができてしまいますか。"
  Hint (hidden := true) "入力例　`exact Fin.elim0 ({e} 0)`"
  exact Fin.elim0 (e 0)

NewTheorem TextII.countableIffEnumeration

Conclusion "
### 証明を振り返る
`e : ℕ → Fin 0` があると、どの自然数を入れても空の型の元ができてしまいます。`Fin.elim0` で矛盾が得られます。空の型からの単射と、空の型への列挙の違いがここにあります。
"
