# frozen_string_literal: true

module Shape
  module_function

  def encode(value, shape, named = {})
    return value if %w[nat int string].include?(shape)
    return value ? 1 : 0 if shape == "bool"
    return [value].pack("Q").unpack1("D") if shape == "float"
    return encode(value, named.fetch(shape), named) if shape.is_a?(String)
    return value.map { encode(_1, shape["array"], named) } if shape.key?("array")
    return value.reverse.inject(0) { |tail, x| Fixture::Lydite::Ctor.new(1, [encode(x, shape["list"], named), tail]) } if shape.key?("list")

    named[shape["name"]] = shape unless shape["name"].empty?
    ctors = shape.fetch("ind")
    tag = ctors.index { |name, _| name == value.fetch("ctor") }
    fields = value.fetch("fields").zip(ctors[tag][1]).map { |v, s| encode(v, s, named) }
    fields.empty? ? tag : Fixture::Lydite::Ctor.new(tag, fields)
  end

  def decode(value, shape, named = {})
    return value if %w[nat int string].include?(shape)
    return value == 1 if shape == "bool"
    return value.nan? ? 0x7ff8000000000000 : [value].pack("D").unpack1("Q") if shape == "float"
    return decode(value, named.fetch(shape), named) if shape.is_a?(String)
    return value.map { decode(_1, shape["array"], named) } if shape.key?("array")
    return list_to_a(value).map { decode(_1, shape["list"], named) } if shape.key?("list")

    named[shape["name"]] = shape unless shape["name"].empty?
    name, field_shapes = shape.fetch("ind").fetch(Fixture::Lydite.tag(value))
    objs = value.is_a?(Integer) ? [] : value.objs
    {"ctor" => name, "fields" => objs.zip(field_shapes).map { |v, s| decode(v, s, named) }}
  end

  def list_to_a(list)
    out = []
    until list == 0
      out << list.objs[0]
      list = list.objs[1]
    end
    out
  end
end
