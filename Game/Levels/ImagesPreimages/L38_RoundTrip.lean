import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 38
Title "総仕上げ：全単射なら二つの操作で元に戻る"

Introduction "
第30問では入力の集合、第36問では出力の集合から出発しました。全単射の二つの性質をどちらの往復に使うと、それぞれの集合を復元できるでしょうか。
"

/-- 総仕上げ：全単射なら二つの操作で元に戻る。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Bijective f) (S : Set α) (T : Set β) : f ⁻¹' (f '' S) = S ∧ f '' (f ⁻¹' T) = T := by
  Hint "二つの集合の等号を別々に証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "全単射の単射性を使い、像の逆像が元に戻ることを示します。"
  Hint (hidden := true) "入力例　`exact TextII.preimageImageOfInjective {f} {hf}.1 {S}`"
  exact TextII.preimageImageOfInjective f hf.1 S
  Hint "全単射の全射性を使い、逆像の像が元に戻ることを示します。"
  Hint (hidden := true) "入力例　`exact TextII.imagePreimageOfSurjective {f} {hf}.2 {T}`"
  exact TextII.imagePreimageOfSurjective f hf.2 T

NewTheorem TextII.preimageImageOfInjective TextII.imagePreimageOfSurjective TextII.imagePreimageEqInterRange TextII.injectiveOfPreimageImage TextII.preimageEqInverseImage TextII.preimageUnion TextII.preimageInter TextII.preimageCompl TextII.preimageDiff TextII.imageUnion TextII.imageInterOfInjective TextII.imageInterCounterexample TextII.preimageImageCounterexample TextII.imagePreimageCounterexample TextII.squareImageExample TextII.squarePreimageExample

Conclusion "
### 証明を振り返る
像を逆像で戻すときは単射性が余分な入力を防ぎ、逆像を像で戻すときは全射性が出力の欠落を防ぎます。全単射なら両方が成立します。
"
