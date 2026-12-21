import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 37
Title "Fin 3 と Fin 2 の間に全単射はない"

Introduction "
第36問で見た現象は、三つの番号とそのうち二つの番号でも起こりますか。第16問で証明した個数の一意性に戻りましょう。
"

/-- Fin 3 と Fin 2 の間に全単射はない。 -/
Statement : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  Hint "全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "その全単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "要素数の一意性から番号の個数が等しいことを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 {e}`"
  have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e
  Hint "矛盾する数値の等号を処理します。"
  Hint (hidden := true) "入力例　`norm_num at {heq}`"
  norm_num at heq

NewTheorem TextII.posNatInfinite

Conclusion "
### 紙の証明
`Fin 3` と `Fin 2` の間に全単射があると仮定します。第16問から 3 = 2 が従います。これは矛盾なので、三つの番号と二つの番号を過不足なく一対一に対応させることはできません。
"
