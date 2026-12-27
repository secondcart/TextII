import Game.Doc.Support
import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 28
Title "乗法を保つ全射では 1 の像が左単位元になる"

Introduction "
乗法を保つ全射 `f` があるとすれば、`f 1` を左から掛けると任意の偶数 `y` はどう変わるでしょうか。
"

/-- 乗法を保つ全射では 1 の像が左単位元になる。 -/
Statement (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  Hint (strict := true) "全射性を使い、選んだ偶数の原像を一つ取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hs} {y} with ⟨n, hn⟩`"
  rcases hs y with ⟨n, hn⟩
  Hint (strict := true) "1 とその原像の積に、乗法を保つ仮定を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {hm} 1 {n}`"
  have he := hm 1 n
  Hint "整数の単位元の性質と、原像を取ったときの等式で書き換えます。"
  Hint (hidden := true) "入力例　`rw [one_mul, {hn}] at {he}`"
  rw [one_mul, hn] at he
  Hint "目標の向きに等号をそろえましょう。"
  Hint (hidden := true) "入力例　`exact {he}.symm`"
  exact he.symm

NewTheorem TextII.oneNotEven one_mul

Conclusion "
### 証明を振り返る
`y = f n` と書けるので、`f 1` を掛けても `f (1 * n) = f n = y` です。すべての偶数について言えるのは、`f` が全射だからです。
"
