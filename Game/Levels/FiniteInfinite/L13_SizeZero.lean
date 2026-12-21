import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 13
Title "帰納法の基底段階"

Introduction "
個数の一意性を、左側が空の場合から調べます。第2問の結果から、右側に元があると全単射のどちらの向きで困るでしょうか。
"

/-- 帰納法の基底段階。 -/
Statement : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  Hint "n と全単射 e を導入します。"
  Hint (hidden := true) "入力例　`intro n e`"
  intro n e
  Hint "{n} が0か後続かに場合分けします。"
  Hint (hidden := true) "入力例　`cases {n}`"
  cases n
  Hint "n=0 の場合は反射律です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "右側から番号を一つ選ぶと、逆写像でどの型に戻りますか。そこに元はありますか。"
  Hint (hidden := true) "入力例　`exact Fin.elim0 ({e}.symm 0)`"
  exact Fin.elim0 (e.symm 0)

Conclusion "
### 紙の証明
n が正なら、例えば右側の番号 0 を逆写像で戻すと `Fin 0` の元が得られます。第2問よりそのような元は存在しないので、n は 0 です。
"
