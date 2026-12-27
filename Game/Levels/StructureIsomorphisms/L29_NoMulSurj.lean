import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 29
Title "乗法を保つ全射は存在しない"

Introduction "
第28問の等式が一つでも 0 でない偶数について成り立つと、`f 1` の値は何に限られるでしょうか。

この条件は、乗法を保つ全射の候補すべてに共通です。
"

/-- 乗法を保つ全射は存在しない。 -/
Statement (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  Hint (strict := true) "具体的な 0 でない偶数を選び、第28問の定理を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.mulUnitImage {f} {hs} {hm} (TextII.evenDouble 1)`"
  have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)
  Hint "選んだ偶数の値を整数として書き直します。"
  Hint (hidden := true) "入力例　`change ({f} 1).val * 2 = 2 at {he}`"
  change (f 1).val * 2 = 2 at he
  Hint (strict := true) "その積の等式から、左の因子について何が分かりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hone : ({f} 1).val = 1 := by omega`"
  have hone : (f 1).val = 1 := by omega
  Hint (strict := true) "`f 1` が偶数であることを部分型から取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hev := ({f} 1).property`"
  have hev := (f 1).property
  Hint "判明した値を、偶数であるという条件に代入します。"
  Hint (hidden := true) "入力例　`rw [{hone}] at {hev}`"
  rw [hone] at hev
  Hint "第27問のどの結論に反しますか。"
  Hint (hidden := true) "入力例　`exact TextII.oneNotEven {hev}`"
  exact TextII.oneNotEven hev

NewTheorem TextII.mulUnitImage

Conclusion "
### 証明を振り返る
例えば 2 を変えずに保つには、`(f 1).val * 2 = 2` より `(f 1).val = 1` です。これは第27問に反します。写像の式を指定せずに、乗法を保つ全射の候補をすべて排除できました。
"
