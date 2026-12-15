import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 29
Title "乗法を保つ全射は存在しない"

Introduction "全射性だけで矛盾します。特定の写像の失敗ではなく、すべての候補を排除します。"

/-- 乗法を保つ全射は存在しない。 -/
Statement (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  Hint "左単位元の性質を偶数2に適用します。"
  have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)
  Hint "偶数2の値を展開します。"
  change (f 1).val * 2 = 2 at he
  Hint "整数の消去により1の像の値は1です。"
  have hone : (f 1).val = 1 := by omega
  Hint "1の像は偶数であるという証明を取ります。"
  have hev := (f 1).property
  Hint "値を1に書き換えます。"
  rw [hone] at hev
  Hint "1が偶数でないことと矛盾します。"
  exact TextII.oneNotEven hev

NewTheorem TextII.mulUnitImage

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
