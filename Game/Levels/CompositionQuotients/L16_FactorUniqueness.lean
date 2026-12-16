import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 16
Title "命題16.4：商集合を通る写像の一意性"

Introduction "別の候補 H が同じ合成を満たすと仮定します。商写像の全射性がすべての値を決めます。"

/-- 命題16.4：商集合を通る写像の一意性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  Hint "任意の商型の元 q における値を比較します。"
  Hint (hidden := true) "入力例：`funext q`。変数名は画面に合わせてください。"
  funext q
  Hint "商写像の全射性を利用して代表元を得ます。"
  Hint (hidden := true) "入力例：`rcases TextII.projectionSurjective s q with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  Hint "q を射影された a に置き換えます。"
  Hint (hidden := true) "入力例：`rw [← ha]`。変数名は画面に合わせてください。"
  rw [← ha]
  Hint "descend の値を元の写像の値へ帰着します。"
  Hint (hidden := true) "入力例：`change H (TextII.projection s a) = f a`。変数名は画面に合わせてください。"
  change H (TextII.projection s a) = f a
  Hint (strict := true) "写像の等号に入力 a を適用します。"
  Hint (hidden := true) "入力例：`have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH`。変数名は画面に合わせてください。"
  have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH
  Hint "等号の向きを逆にします。"
  Hint (hidden := true) "入力例：`exact hv.symm`。変数名は画面に合わせてください。"
  exact hv.symm

NewTheorem TextII.factorExist

Conclusion "商写像の全射性によって候補の値はすべて決まります。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 任意の商型の元 q における値を比較します。 Lean：`funext q`\n2. 仮定を分解し、必要な証人や条件を取り出す。 商写像の全射性を利用して代表元を得ます。 Lean：`rcases TextII.projectionSurjective s q with ⟨a, ha⟩`\n3. 等式または同値を用いて書き換える。 q を射影された a に置き換えます。 Lean：`rw [← ha]`\n4. 定義上等しい具体的な式に読み替える。 descend の値を元の写像の値へ帰着します。 Lean：`change H (TextII.projection s a) = f a`\n5. 後で利用する中間結果を証明する。 写像の等号に入力 a を適用します。 Lean：`have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH`\n6. 得られた証明を現在の結論に適用する。 等号の向きを逆にします。 Lean：`exact hv.symm`"
