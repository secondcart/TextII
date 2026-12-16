import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 15
Title "帰納段階"

Introduction "
Fin (m+1) は空ではありません。n が0なら矛盾し、後続なら前問の定理を適用します。
"

/-- 帰納段階。 -/
Statement (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  Hint (strict := true) "n と全単射 e を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro n e`"
  intro n e
  Hint (strict := true) "{n} が0か後続かに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {n}`"
  cases n
  Hint (strict := true) "0 を {e} で送ると Fin 0 の元が得られるため矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Fin.elim0 ({e} 0)`"
  exact Fin.elim0 (e 0)
  Hint (strict := true) "後続の場合は前問の帰納段階を使います。二番目の引数は {e} から推論できます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.finSizeSuccSucc {m} _ {ih} {e}`"
  exact TextII.finSizeSuccSucc m _ ih e

NewTheorem TextII.finSizeSuccSucc

Conclusion "
### 紙の証明
右側が空なら、左側の番号 0 の行き先がない。そこで右側の個数を k+1 と書ける。両側から対応する一組を除くと帰納法の仮定が使え、m = k から結論が従う。
"
