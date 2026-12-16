import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 29
Title "乗法を保つ全射は存在しない"

Introduction "
乗法を保つ全射なら 1 の行き先は、すべての出力に掛けても値を変えません。偶数だけからなる集合にそのような元があるでしょうか。

全射性だけで矛盾します。特定の写像の失敗ではなく、すべての候補を排除します。
"

/-- 乗法を保つ全射は存在しない。 -/
Statement (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  Hint (strict := true) "左単位元の性質を偶数2に適用します。途中で使う `↑({f} 1) * ↑(TextII.evenDouble 1) = ↑(TextII.evenDouble 1)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.mulUnitImage {f} {hs} {hm} (TextII.evenDouble 1)`"
  have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)
  Hint (strict := true) "偶数2の値を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change ({f} 1).val * 2 = 2 at {he}`"
  change (f 1).val * 2 = 2 at he
  Hint (strict := true) "整数の消去により1の像の値は1です。途中で使う `↑({f} 1) = 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hone : ({f} 1).val = 1 := by omega`"
  have hone : (f 1).val = 1 := by omega
  Hint (strict := true) "1の像は偶数であるという証明を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`have hev := ({f} 1).property`"
  have hev := (f 1).property
  Hint (strict := true) "値を1に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hone}] at {hev}`"
  rw [hone] at hev
  Hint (strict := true) "1が偶数でないことと矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.oneNotEven {hev}`"
  exact TextII.oneNotEven hev

NewTheorem TextII.mulUnitImage

Conclusion "
### 証明を振り返る
y = 2 に左単位元の条件を使うと、f 1 の値は 1 でなければなりません。1 は偶数ではないため、そのような全射は存在しません。
"
