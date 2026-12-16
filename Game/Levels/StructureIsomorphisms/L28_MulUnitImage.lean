import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 28
Title "乗法を保つ全射は1の像を左単位元に送る"

Introduction "
乗法を保つ全射なら 1 の行き先は、すべての出力に掛けても値を変えません。偶数だけからなる集合にそのような元があるでしょうか。

途中で `↑(f (1 * n)) = ↑(f 1) * ↑(f n)` が分かると、どの条件に使えるでしょうか。
"

/-- 乗法を保つ全射は1の像を左単位元に送る。 -/
Statement (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  Hint (strict := true) "全射性から任意の偶数の原像を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hs} {y} with ⟨n, hn⟩`"
  rcases hs y with ⟨n, hn⟩
  Hint (strict := true) "乗法保存を1と原像に適用します。途中で使う `↑({f} (1 * {n})) = ↑({f} 1) * ↑({f} {n})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {hm} 1 {n}`"
  have he := hm 1 n
  Hint (strict := true) "1は整数の乗法の単位元です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [one_mul, {hn}] at {he}`"
  rw [one_mul, hn] at he
  Hint (strict := true) "目標は `↑({f} 1) * ↑{y} = ↑{y}` です。等号の向きを反転します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {he}.symm`"
  exact he.symm

NewTheorem TextII.oneNotEven

Conclusion "
### 証明を振り返る
任意の偶数 y を全射性により f n と書きます。積が保たれるなら f 1 と y の積は f (1 × n) = y となり、f 1 は左単位元です。
"
