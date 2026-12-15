import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 28
Title "乗法を保つ全射は1の像を左単位元に送る"

Introduction "乗法を保つ全射は1の像を左単位元に送る。定義と既習の定理を一つずつ使いましょう。"

/-- 乗法を保つ全射は1の像を左単位元に送る。 -/
Statement (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  Hint "全射性から任意の偶数の原像を取ります。"
  rcases hs y with ⟨n, hn⟩
  Hint "乗法保存を1と原像に適用します。"
  have he := hm 1 n
  Hint "1は整数の乗法の単位元です。"
  rw [one_mul, hn] at he
  Hint "等号の向きを反転します。"
  exact he.symm

NewTheorem TextII.oneNotEven

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
