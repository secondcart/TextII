import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 15
Title "帰納段階"

Introduction "
第14問で扱わなかった場合が一つあります。左側が空でないとき、右側の個数 n についてどんな場合分けをすればすべてを扱えますか。
"

/-- 帰納段階。 -/
Statement (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  Hint "n と全単射 e を導入します。"
  Hint (hidden := true) "入力例　`intro n e`"
  intro n e
  Hint "{n} が0か後続かに分けます。"
  Hint (hidden := true) "入力例　`cases {n}`"
  cases n
  Hint "左側から番号を一つ選んで {e} で送ると、行き先の型に元はありますか。"
  Hint (hidden := true) "入力例　`exact Fin.elim0 ({e} 0)`"
  exact Fin.elim0 (e 0)
  Hint "後続の場合には、第14問の `TextII.finSizeSuccSucc` で帰納法の仮定を使えます。二番目の引数は {e} から推論できます。"
  Hint (hidden := true) "入力例　`exact TextII.finSizeSuccSucc {m} _ {ih} {e}`"
  exact TextII.finSizeSuccSucc m _ ih e

NewTheorem TextII.finSizeSuccSucc

Conclusion "
### 紙の証明
右側が空なら、左側の番号 0 に行き先がありません。したがって右側の個数は `k + 1` と書けます。第14問のように一組を取り除くと `m = k` が得られるので、もとの二つの個数も等しくなります。
"
