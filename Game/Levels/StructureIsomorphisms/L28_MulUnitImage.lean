import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 28
Title "乗法を保つ全射は1の像を左単位元に送る"

Introduction "乗法を保つ全射は1の像を左単位元に送る。定義と既習の定理を一つずつ使いましょう。"

/-- 乗法を保つ全射は1の像を左単位元に送る。 -/
Statement (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  Hint "全射性から任意の偶数の原像を取ります。"
  Hint (hidden := true) "入力例：`rcases hs y with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases hs y with ⟨n, hn⟩
  Hint (strict := true) "乗法保存を1と原像に適用します。"
  Hint (hidden := true) "入力例：`have he := hm 1 n`。変数名は画面に合わせてください。"
  have he := hm 1 n
  Hint "1は整数の乗法の単位元です。"
  Hint (hidden := true) "入力例：`rw [one_mul, hn] at he`。変数名は画面に合わせてください。"
  rw [one_mul, hn] at he
  Hint "等号の向きを反転します。"
  Hint (hidden := true) "入力例：`exact he.symm`。変数名は画面に合わせてください。"
  exact he.symm

NewTheorem TextII.oneNotEven

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 全射性から任意の偶数の原像を取ります。 Lean：`rcases hs y with ⟨n, hn⟩`\n2. 後で利用する中間結果を証明する。 乗法保存を1と原像に適用します。 Lean：`have he := hm 1 n`\n3. 等式または同値を用いて書き換える。 1は整数の乗法の単位元です。 Lean：`rw [one_mul, hn] at he`\n4. 得られた証明を現在の結論に適用する。 等号の向きを反転します。 Lean：`exact he.symm`"
