import Game.Levels.ImagesPreimages.L01_ImageMembership
import Game.Levels.ImagesPreimages.L02_ImageIntro
import Game.Levels.ImagesPreimages.L03_PreimageMembership
import Game.Levels.ImagesPreimages.L04_PreimageIntro
import Game.Levels.ImagesPreimages.L05_PreimageInverseImage
import Game.Levels.ImagesPreimages.L06_ProductNonneg
import Game.Levels.ImagesPreimages.L07_SqLeLower
import Game.Levels.ImagesPreimages.L08_SqLeUpper
import Game.Levels.ImagesPreimages.L09_SqLeBound
import Game.Levels.ImagesPreimages.L10_BoundLeSq
import Game.Levels.ImagesPreimages.L11_SqLeTwo
import Game.Levels.ImagesPreimages.L12_OneLeSq
import Game.Levels.ImagesPreimages.L13_SquareImageInterval
import Game.Levels.ImagesPreimages.L14_SquareImageExample
import Game.Levels.ImagesPreimages.L15_SquarePreimageExample
import Game.Levels.ImagesPreimages.L16_SquarePreimageEmpty
import Game.Levels.ImagesPreimages.L17_SquarePreimagePoint
import Game.Levels.ImagesPreimages.L18_PreimageUnion
import Game.Levels.ImagesPreimages.L19_PreimageInter
import Game.Levels.ImagesPreimages.L20_PreimageCompl
import Game.Levels.ImagesPreimages.L21_PreimageDiff
import Game.Levels.ImagesPreimages.L22_ImageUnion
import Game.Levels.ImagesPreimages.L23_ImageInterSubset
import Game.Levels.ImagesPreimages.L24_ImageInterInjective
import Game.Levels.ImagesPreimages.L25_SquareImageMinusOne
import Game.Levels.ImagesPreimages.L26_SquareImageOne
import Game.Levels.ImagesPreimages.L27_ImageInterCounterexample
import Game.Levels.ImagesPreimages.L28_SubsetPreimageImage
import Game.Levels.ImagesPreimages.L29_PreimageImageCounterexample
import Game.Levels.ImagesPreimages.L30_PreimageImageInjective
import Game.Levels.ImagesPreimages.L31_InjectiveOfPreimageImage
import Game.Levels.ImagesPreimages.L32_ImagePreimageSubset
import Game.Levels.ImagesPreimages.L33_SquarePreimageUnit
import Game.Levels.ImagesPreimages.L34_SquareImageUnit
import Game.Levels.ImagesPreimages.L35_ImagePreimageCounterexample
import Game.Levels.ImagesPreimages.L36_ImagePreimageSurjective
import Game.Levels.ImagesPreimages.L37_ImagePreimageRange
import Game.Levels.ImagesPreimages.L38_RoundTrip

World "ImagesPreimages"
Title "第15回　像と逆像"
Introduction "
平方写像で [−1, 1] の逆像を取り、その集合をもう一度写すと元に戻るでしょうか。逆に、入力を先に写してから逆像を取るとどうでしょうか。

像では指定された出力に届く入力を探します。逆像では今見ている入力がどこに届くかを調べます。この違いに注目して、区間の計算、集合演算、二つの往復を順に考えましょう。第14回で学んだ単射と全射がそれぞれどの場面で役立つかも確かめます。

証人や反例は入力例を開く前に考えてみてください。正しい別の値を選んでも、続くヒントが表示されないことがあります。
"
Conclusion "
### 同じ入力を使えるか
逆像は和集合・共通部分・補集合・差集合の四つをすべて保ちます。一つの入力 x について同じ出力 `f x` を調べるからです。像が一般に保つのは、この四つのうち和集合です。共通部分では二つの像の証人が違うことがありますが、単射なら同じ出力を与える入力が一致し、等号が成り立ちます。

### 入力からの往復と単射
`S ⊆ f ⁻¹' (f '' S)` はいつでも成り立ちます。同じ値に写る別の入力があると、逆像に余分な元が加わります。第30・31問で、どの S も元に戻ることと単射性が同値だと分かりました。

### 出力からの往復と全射
`f '' (f ⁻¹' T) = T ∩ Set.range f` です。平方写像で [−1, 1] から出発すると、戻るのは [0, 1] だけです。どの T も元に戻るのは全射のとき、かつそのときに限ります。逆向きは、各出力を一点集合にして調べられます。

### 排中律を使ったところ
第7問は `by_contra`、第10問は `by_cases` と `by_contra` で排中律を使いました。第8・9問は第7問の結果を使い、第12〜15・17・33〜35問の計算にもこれらの結果が関わります。第11問で使う第9問の逆方向は積の非負性だけで示せます。第16問の空集合の計算、第18〜21問の逆像の公式、第22問の和集合の像にも排中律は不要です。

次に学べるのは第26回「整数・有理数・実数の構成」です。
"
