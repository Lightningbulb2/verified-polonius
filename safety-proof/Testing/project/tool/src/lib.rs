extern crate proc_macro;
use proc_macro::{TokenStream, TokenTree};
#[proc_macro_derive(Name)]
pub fn name(input: TokenStream) -> TokenStream {
    let mut it = input.into_iter().skip_while(|t| !matches!(t, TokenTree::Ident(i) if matches!(i.to_string().as_str(), "struct" | "enum")));
    it.next();
    let n = it.next().unwrap().to_string();
    format!("impl {n} {{ fn name() -> &'static str {{ \"{n}\" }} }}").parse().unwrap()
}
